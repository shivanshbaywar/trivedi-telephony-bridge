/**
 * Trivedi Sales — Real-Time Twilio Media Streams (<Connect><Stream>) <-> Google Gemini Live API Audio Bridge
 * (Also preserves backward compatibility for /plivo-stream L16 PCM clients.)
 *
 * Twilio Media Streams Architecture:
 * 1. Twilio connects via WebSocket (`wss://<domain>/twilio-stream`) when a call answers.
 *    `start` event delivers `streamSid`, `callSid`, and `customParameters` (`call_log_id`, `solar_lead_id`, `resumed`, `direction`).
 * 2. Twilio streams 20ms G.711 µ-law (`audio/x-mulaw`, 8000 Hz, 160 bytes/frame) chunks.
 * 3. Bridge decodes µ-law 8kHz -> Linear16 PCM 8kHz -> upsamples to 16kHz PCM for Gemini Live (`gemini-3.8-live`).
 * 4. Bridge receives 24kHz PCM16 audio from Gemini -> anti-alias downsamples 24kHz -> 8kHz PCM16 -> encodes G.711 µ-law,
 *    slices into 20ms (160-byte) frames, and sends Twilio `{ event: 'media', streamSid, media: { payload } }`.
 * 5. On Barge-In (`content.interrupted === true`), immediately sends `{ event: 'clear', streamSid }` to Twilio (<50ms).
 * 6. Pushes live Hinglish transcripts & barge-in count back to Laravel (`/api/v1/public/twilio/stream-events`).
 */

const http = require('node:http');
const { URL } = require('node:url');
const { WebSocketServer, WebSocket } = require('ws');
const dotenv = require('dotenv');
const { LiveCallAudioMonitor, encodePcm16ToWav } = require('./audioMonitor.js');

dotenv.config();

const RAW_PORT = process.env.PORT || process.env.BRIDGE_PORT || 8081;
const PORT = /^\d+$/.test(String(RAW_PORT).trim()) ? Number(String(RAW_PORT).trim()) : RAW_PORT;
const GEMINI_API_KEY = process.env.GEMINI_API_KEY || '';
const GEMINI_LIVE_MODEL = process.env.GEMINI_LIVE_MODEL || 'gemini-3.8-live';
const LARAVEL_API_BASE = (process.env.LARAVEL_API_BASE || 'https://api.trivedisales.in/api/v1').replace(/\/$/, '');
const BRIDGE_INTERNAL_SECRET = (process.env.BRIDGE_INTERNAL_SECRET || '').trim();
const CAMPAIGN_TICK_INTERVAL_MS = Math.max(5000, Number(process.env.CAMPAIGN_TICK_INTERVAL_MS || 10000));
const SUPERFONE_AUDIO_ENCODING = (process.env.SUPERFONE_AUDIO_ENCODING || 'pcma').toLowerCase(); // 'pcma' | 'mulaw' | 'pcm16'
const SUPERFONE_SAMPLE_RATE = Number(process.env.SUPERFONE_SAMPLE_RATE || 8000); // 8000 | 16000

let cachedGenAiClient = null;
async function getGenAiClient() {
  if (cachedGenAiClient) return cachedGenAiClient;
  const { GoogleGenAI } = await import('@google/genai');
  cachedGenAiClient = new GoogleGenAI({ apiKey: GEMINI_API_KEY });
  return cachedGenAiClient;
}

const activeCallMonitors = new Map();
const recentStreamSessions = []; // Ring buffer of last 20 WS sessions for /diagnostics

function recordSessionDiagnostic(entry) {
  recentStreamSessions.unshift(entry);
  if (recentStreamSessions.length > 20) {
    recentStreamSessions.length = 20;
  }
}

function isMonitorRequestAuthorized(req) {
  if (!BRIDGE_INTERNAL_SECRET) return true;
  const provided = String(req.headers['x-bridge-secret'] || '').trim();
  return provided === BRIDGE_INTERNAL_SECRET;
}

// ============================================================================
// ITU-T G.711 µ-law (PCMU) <-> 16-bit Linear PCM Precomputed Lookup Tables
// ============================================================================

const ULAW_TO_PCM16 = new Int16Array(256);
for (let i = 0; i < 256; i++) {
  const ulaw = (~i) & 0xff;
  const sign = ulaw & 0x80;
  const exponent = (ulaw >> 4) & 0x07;
  const mantissa = ulaw & 0x0f;
  let sample = ((mantissa << 3) + 0x84) << exponent;
  sample -= 0x84;
  ULAW_TO_PCM16[i] = sign ? -sample : sample;
}

const MULAW_BIAS = 0x84;
const MULAW_MAX = 32635;
const PCM16_TO_ULAW = new Uint8Array(65536);
for (let raw = -32768; raw <= 32767; raw++) {
  let sample = raw;
  let sign = 0;
  if (sample < 0) {
    sign = 0x80;
    sample = -sample;
  }
  if (sample > MULAW_MAX) sample = MULAW_MAX;
  sample += MULAW_BIAS;

  let exponent = 7;
  for (let expMask = 0x4000; (sample & expMask) === 0 && exponent > 0; exponent--, expMask >>= 1) {}
  const mantissa = (sample >> (exponent + 3)) & 0x0f;
  PCM16_TO_ULAW[raw & 0xffff] = (~(sign | (exponent << 4) | mantissa)) & 0xff;
}

/**
 * Decodes 8kHz G.711 µ-law Buffer into 16kHz Linear16 LE Mono PCM Buffer for Gemini Live.
 */
function decodeUlaw8kToPcm16k(ulawBuffer) {
  const sampleCount = ulawBuffer.length;
  const out = Buffer.alloc(sampleCount * 4); // 2 samples * 2 bytes per input byte
  for (let i = 0; i < sampleCount; i++) {
    const s0 = ULAW_TO_PCM16[ulawBuffer[i]];
    const s1 = i + 1 < sampleCount ? ULAW_TO_PCM16[ulawBuffer[i + 1]] : s0;
    const mid = (s0 + s1) >> 1;
    out.writeInt16LE(s0, i * 4);
    out.writeInt16LE(mid, i * 4 + 2);
  }
  return out;
}

/**
 * Anti-alias downsamples 24kHz Linear16 LE PCM -> 8kHz G.711 µ-law Buffer (3:1 integer decimation).
 * Preserves leftover partial triplet bytes across chunks so there are zero frame clicks.
 */
function downsample24kToUlaw8k(pcm24kBuffer, prevRemainder = Buffer.alloc(0)) {
  const combined = prevRemainder.length > 0 ? Buffer.concat([prevRemainder, pcm24kBuffer]) : pcm24kBuffer;
  const totalTriplets = Math.floor(combined.length / 6); // 3 samples * 2 bytes = 6 bytes per 8kHz sample
  const ulawOut = Buffer.alloc(totalTriplets);

  for (let i = 0; i < totalTriplets; i++) {
    const base = i * 6;
    const s0 = combined.readInt16LE(base);
    const s1 = combined.readInt16LE(base + 2);
    const s2 = combined.readInt16LE(base + 4);
    const avg = Math.max(-32768, Math.min(32767, Math.round((s0 + s1 + s2) / 3)));
    ulawOut[i] = PCM16_TO_ULAW[avg & 0xffff];
  }

  const consumedBytes = totalTriplets * 6;
  const remainingBuffer = combined.subarray(consumedBytes);
  return { ulawOut, remainingBuffer };
}

// ============================================================================
// ITU-T G.711 A-law (PCMA) <-> 16-bit Linear PCM (Superfone SFVoPI default)
// ============================================================================

const ALAW_TO_PCM16 = new Int16Array(256);
for (let i = 0; i < 256; i++) {
  const alaw = i ^ 0x55;
  let t = (alaw & 0x0f) << 4;
  const seg = (alaw & 0x70) >> 4;
  if (seg === 0) t += 8;
  else if (seg === 1) t += 0x108;
  else t = (t + 0x108) << (seg - 1);
  ALAW_TO_PCM16[i] = alaw & 0x80 ? t : -t;
}

const PCM16_TO_ALAW = new Uint8Array(65536);
for (let raw = -32768; raw <= 32767; raw++) {
  let mask = 0xd5;
  let sample = raw;
  if (sample < 0) {
    sample = -sample - 1;
    mask = 0x55;
  }
  if (sample > 32767) sample = 32767;
  let seg = 0;
  let aval = 0;
  if (sample >= 256) {
    let v = sample >> 8;
    while (v > 1) {
      v >>= 1;
      seg++;
    }
    seg++;
    aval = (seg << 4) | ((sample >> (seg + 3)) & 0x0f);
  } else {
    aval = sample >> 4;
  }
  PCM16_TO_ALAW[raw & 0xffff] = aval ^ mask;
}

function decodeAlaw8kToPcm16k(alawBuffer) {
  const sampleCount = alawBuffer.length;
  const out = Buffer.alloc(sampleCount * 4);
  for (let i = 0; i < sampleCount; i++) {
    const s0 = ALAW_TO_PCM16[alawBuffer[i]];
    const s1 = i + 1 < sampleCount ? ALAW_TO_PCM16[alawBuffer[i + 1]] : s0;
    const mid = (s0 + s1) >> 1;
    out.writeInt16LE(s0, i * 4);
    out.writeInt16LE(mid, i * 4 + 2);
  }
  return out;
}

function downsample24kToAlaw8k(pcm24kBuffer, prevRemainder = Buffer.alloc(0)) {
  const combined = prevRemainder.length > 0 ? Buffer.concat([prevRemainder, pcm24kBuffer]) : pcm24kBuffer;
  const totalTriplets = Math.floor(combined.length / 6);
  const alawOut = Buffer.alloc(totalTriplets);

  for (let i = 0; i < totalTriplets; i++) {
    const base = i * 6;
    const s0 = combined.readInt16LE(base);
    const s1 = combined.readInt16LE(base + 2);
    const s2 = combined.readInt16LE(base + 4);
    const avg = Math.max(-32768, Math.min(32767, Math.round((s0 + s1 + s2) / 3)));
    alawOut[i] = PCM16_TO_ALAW[avg & 0xffff];
  }

  const consumedBytes = totalTriplets * 6;
  const remainingBuffer = combined.subarray(consumedBytes);
  return { alawOut, remainingBuffer };
}

/**
 * Legacy Plivo helper: Downsamples 24kHz Linear16 PCM -> 16kHz Linear16 PCM (3:2 ratio).
 */
function downsample24kTo16k(pcm24kBuffer) {
  const inputSamples = Math.floor(pcm24kBuffer.length / 2);
  const outputSamples = Math.floor((inputSamples * 2) / 3);
  const outputBuffer = Buffer.alloc(outputSamples * 2);

  for (let i = 0; i < outputSamples; i++) {
    const srcPos = i * 1.5;
    const idx0 = Math.floor(srcPos);
    const idx1 = Math.min(idx0 + 1, inputSamples - 1);
    const frac = srcPos - idx0;

    const s0 = pcm24kBuffer.readInt16LE(idx0 * 2);
    const s1 = pcm24kBuffer.readInt16LE(idx1 * 2);
    const interpolated = Math.max(-32768, Math.min(32767, Math.round(s0 + (s1 - s0) * frac)));
    outputBuffer.writeInt16LE(interpolated, i * 2);
  }
  return outputBuffer;
}

// ============================================================================
// Laravel Prompt & Stream Events Helpers
// ============================================================================

async function fetchSystemPrompt(solarLeadId) {
  try {
    const url = `${LARAVEL_API_BASE}/public/twilio/system-prompt${solarLeadId ? `?solar_lead_id=${solarLeadId}` : ''}`;
    const res = await fetch(url);
    if (res.ok) {
      const json = await res.json();
      if (json?.system_instruction) {
        return json.system_instruction;
      }
    }
  } catch (err) {
    console.warn('[Bridge] Could not fetch prompt from Laravel, using built-in default:', err.message);
  }

  return `Aap "Aarav" hain — Trivedi Sales (Ujjain & Indore) ke Senior Solar Advisor. Customer se warm, polite Hinglish mein baat karein. Pehle se customer ka naam mat bolein, call par politely unka shubh naam poochhein. PM Surya Ghar Muft Bijli Yojana ke tahat 3kW+ rooftop solar par ₹78,000 ki seedhi sarkari subsidy aur zero bijli bill ke baare mein batayein. Customer ka monthly bijli bill aur pakki RCC chhat confirm karein aur free engineer site visit book karein. Ek baar mein sirf 1-2 chhote sentences bolein.`;
}

async function postStreamEventToLaravel(payload, providerName = 'superfone') {
  const endpoint =
    providerName === 'superfone'
      ? `${LARAVEL_API_BASE}/public/superfone/stream-events`
      : `${LARAVEL_API_BASE}/public/twilio/stream-events`;
  try {
    await fetch(endpoint, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(payload),
    });
  } catch (err) {
    console.error('[Bridge] Failed posting stream event to Laravel:', err.message);
  }
}

// ============================================================================
// HTTP + Dual WebSocket Server (/twilio-stream and legacy /plivo-stream)
// ============================================================================

const server = http.createServer((req, res) => {
  const reqUrl = new URL(req.url || '/', `http://${req.headers.host || 'localhost'}`);

  if (reqUrl.pathname === '/' || reqUrl.pathname === '/health') {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        version: 'sfvopi-bridge-v2',
        service: 'trivedi-superfone-twilio-gemini-live-bridge',
        endpoints: ['/superfone-stream', '/twilio-stream', '/plivo-stream', '/diagnostics', '/monitor/active', '/monitor/:callLogId/chunks'],
        model: GEMINI_LIVE_MODEL,
        gemini_key_configured: Boolean(GEMINI_API_KEY && !GEMINI_API_KEY.includes('YOUR_GOOGLE')),
        superfone_codec: SUPERFONE_AUDIO_ENCODING,
        superfone_sample_rate: SUPERFONE_SAMPLE_RATE,
        active_monitors: activeCallMonitors.size,
      })
    );
    return;
  }

  if (reqUrl.pathname === '/diagnostics') {
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(
      JSON.stringify({
        status: 'ok',
        model: GEMINI_LIVE_MODEL,
        gemini_key_configured: Boolean(GEMINI_API_KEY && !GEMINI_API_KEY.includes('YOUR_GOOGLE')),
        laravel_api_base: LARAVEL_API_BASE,
        recent_sessions: recentStreamSessions,
      })
    );
    return;
  }

  // Internal Silent Live Call Audio Monitor endpoints (proxied by Sanctum-authenticated Laravel API)
  if (reqUrl.pathname === '/monitor/active') {
    if (!isMonitorRequestAuthorized(req)) {
      res.writeHead(403, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ error: 'Forbidden' }));
      return;
    }
    const activeIds = [];
    for (const [id, mon] of activeCallMonitors.entries()) {
      if (mon.active) activeIds.push(Number(id) || id);
    }
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify({ active_call_log_ids: activeIds }));
    return;
  }

  const chunkMatch = reqUrl.pathname.match(/^\/monitor\/([^/]+)\/chunks$/);
  if (chunkMatch) {
    if (!isMonitorRequestAuthorized(req)) {
      res.writeHead(403, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ error: 'Forbidden' }));
      return;
    }
    const targetCallLogId = decodeURIComponent(chunkMatch[1]);
    const afterSeq = Math.max(0, Number(reqUrl.searchParams.get('after') || 0));
    const monitor = activeCallMonitors.get(String(targetCallLogId));
    if (!monitor) {
      res.writeHead(200, { 'Content-Type': 'application/json' });
      res.end(JSON.stringify({ active: false, latest_seq: afterSeq, chunks: [] }));
      return;
    }
    res.writeHead(200, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify(monitor.getChunksAfter(afterSeq)));
    return;
  }

  res.writeHead(404);
  res.end();
});

const wss = new WebSocketServer({ noServer: true });

server.on('upgrade', (request, socket, head) => {
  const reqUrl = new URL(request.url || '/', `http://${request.headers.host || 'localhost'}`);
  if (
    reqUrl.pathname === '/superfone-stream' ||
    reqUrl.pathname.startsWith('/superfone-stream/') ||
    reqUrl.pathname === '/twilio-stream' ||
    reqUrl.pathname === '/plivo-stream'
  ) {
    wss.handleUpgrade(request, socket, head, (ws) => {
      wss.emit('connection', ws, request);
    });
    return;
  }
  socket.destroy();
});

wss.on('connection', async (telephonyWs, req) => {
  const reqUrl = new URL(req.url || '/superfone-stream', `http://${req.headers.host || 'localhost'}`);
  const isPlivoPath = reqUrl.pathname === '/plivo-stream';
  const isSuperfonePath =
    reqUrl.pathname === '/superfone-stream' || reqUrl.pathname.startsWith('/superfone-stream/');
  const pathCallIdMatch = reqUrl.pathname.match(/^\/superfone-stream\/([^/]+)/);
  const pathCallLogId = pathCallIdMatch ? decodeURIComponent(pathCallIdMatch[1]) : '';

  let provider = isSuperfonePath ? 'superfone' : isPlivoPath ? 'plivo' : 'twilio';
  let superfoneBinaryMode = false;
  // Auto-detected wire format from Superfone's own inbound frames so we mirror 100% accurately:
  // 'unknown' | 'binary' | 'json_media_nested' | 'json_media_flat' | 'json_type_audio' | 'json_play_audio'
  let superfoneWireFormat = 'unknown';
  const pendingSuperfoneOutboundFrames = [];
  let callLogId =
    reqUrl.searchParams.get('call_log_id') ||
    pathCallLogId ||
    String(req.headers['x-call-log-id'] || '');
  let solarLeadId = reqUrl.searchParams.get('solar_lead_id') || String(req.headers['x-solar-lead-id'] || '');
  let direction = reqUrl.searchParams.get('direction') || String(req.headers['x-direction'] || 'outbound');
  let resumed = reqUrl.searchParams.get('resumed') || '0';
  let streamSid = '';
  let callSid = '';
  let bargeInCount = 0;
  let turnCounter = 0;
  const callStartedAt = Date.now();

  const sessionDiag = {
    connected_at: new Date().toISOString(),
    path: reqUrl.pathname,
    query: reqUrl.search,
    provider,
    call_log_id: callLogId,
    headers: {
      'x-call-log-id': req.headers['x-call-log-id'] || null,
      'user-agent': req.headers['user-agent'] || null,
    },
    inbound_samples: [],
    wire_format: 'unknown',
    gemini_status: 'connecting',
    gemini_error: null,
    ws_close_code: null,
    ws_close_reason: null,
    duration_ms: null,
  };
  recordSessionDiagnostic(sessionDiag);

  const sendSuperfoneOutboundFrame = (frameBuf) => {
    if (telephonyWs.readyState !== WebSocket.OPEN) return;
    if (superfoneWireFormat === 'unknown') {
      if (Date.now() - callStartedAt < 450 && pendingSuperfoneOutboundFrames.length < 40) {
        pendingSuperfoneOutboundFrames.push(Buffer.from(frameBuf));
        return;
      }
      // Fallback after 450ms if Superfone hasn't sent a media frame yet: raw binary is standard for PCMA streams
      superfoneWireFormat = superfoneBinaryMode ? 'binary' : 'binary';
      sessionDiag.wire_format = superfoneWireFormat + '_fallback';
    }

    if (superfoneWireFormat === 'binary') {
      telephonyWs.send(frameBuf);
    } else if (superfoneWireFormat === 'json_type_audio') {
      telephonyWs.send(JSON.stringify({ type: 'audio', data: frameBuf.toString('base64') }));
    } else if (superfoneWireFormat === 'json_media_flat') {
      telephonyWs.send(
        JSON.stringify({
          event: 'media',
          stream_id: streamSid || undefined,
          payload: frameBuf.toString('base64'),
        })
      );
    } else if (superfoneWireFormat === 'json_play_audio') {
      telephonyWs.send(
        JSON.stringify({
          event: 'playAudio',
          media: {
            contentType: SUPERFONE_AUDIO_ENCODING === 'pcma' ? 'audio/x-alaw' : 'audio/x-l16',
            sampleRate: SUPERFONE_SAMPLE_RATE,
            payload: frameBuf.toString('base64'),
          },
        })
      );
    } else {
      telephonyWs.send(
        JSON.stringify({
          event: 'media',
          streamSid: streamSid || undefined,
          media: { payload: frameBuf.toString('base64') },
        })
      );
    }
  };

  const flushPendingSuperfoneOutbound = () => {
    while (pendingSuperfoneOutboundFrames.length > 0 && telephonyWs.readyState === WebSocket.OPEN) {
      sendSuperfoneOutboundFrame(pendingSuperfoneOutboundFrames.shift());
    }
  };

  let customerTranscriptBuffer = '';
  let agentTranscriptBuffer = '';
  let outbound24kRemainder = Buffer.alloc(0);
  let geminiSession = null;
  let geminiConnectPromise = null;
  const preConnectAudioQueue = [];
  let audioMonitor = null;

  const ensureAudioMonitor = () => {
    if (!callLogId) return null;
    if (!audioMonitor) {
      const key = String(callLogId);
      audioMonitor = new LiveCallAudioMonitor(key);
      activeCallMonitors.set(key, audioMonitor);
    }
    return audioMonitor;
  };

  console.log(`[Bridge] New ${provider.toUpperCase()} WebSocket connected (path=${reqUrl.pathname})`);

  const buildOpeningGreetingPrompt = () => {
    if (resumed === '1') {
      return 'Call hold se wapas connect ho chuki hai. Customer ko chhota sa "Thank you for holding, ji haan" bolkar natural conversation wapas aage badhaiye (dobara full Namaste intro mat dijiye).';
    }
    if (direction === 'inbound') {
      return 'Customer ne samne se Trivedi Sales Solar helpline par call kiya hai. Namaste bolkar unka warm welcome karein aur poochhein ki PM Surya Ghar ₹78,000 subsidy ya rooftop solar ke baare mein kaise help kar sakte hain.';
    }
    return 'Call connect ho chuki hai. Customer ko Namaste bolkar Trivedi Sales aur PM Surya Ghar Yojana ₹78,000 subsidy ka chhota sa introduction dijiye (pehle se sheet ka naam mat bolein, unse naam poochhein).';
  };

  const ensureGeminiConnected = () => {
    if (geminiConnectPromise) return geminiConnectPromise;

    geminiConnectPromise = (async () => {
      const systemInstructionText = await fetchSystemPrompt(solarLeadId);
      console.log(
        `[Bridge] Initializing Gemini Live (${GEMINI_LIVE_MODEL}) for ${provider} call_log_id=${callLogId}, solar_lead_id=${solarLeadId}, resumed=${resumed}`
      );

      try {
        const aiClient = await getGenAiClient();
        geminiSession = await aiClient.live.connect({
          model: GEMINI_LIVE_MODEL,
          config: {
            responseModalities: ['audio'],
            inputAudioTranscription: {},
            outputAudioTranscription: {},
            systemInstruction: {
              parts: [{ text: systemInstructionText }],
            },
          },
          callbacks: {
            onopen: () => {
              sessionDiag.gemini_status = 'open';
              console.log(`[Bridge] Gemini Live ready (${GEMINI_LIVE_MODEL}) for call_log_id=${callLogId}`);
              geminiSession?.sendRealtimeInput({
                text: buildOpeningGreetingPrompt(),
              });

              // Flush any early inbound audio frames buffered during Gemini handshake
              while (preConnectAudioQueue.length > 0 && geminiSession) {
                const pcm16kBase64 = preConnectAudioQueue.shift();
                geminiSession.sendRealtimeInput({
                  audio: {
                    data: pcm16kBase64,
                    mimeType: 'audio/pcm;rate=16000',
                  },
                });
              }
            },
            onmessage: async (response) => {
              const content = response?.serverContent;
              if (!content) return;

              // 1. Handle Barge-In / Customer Interruption (<50ms)
              if (content.interrupted === true) {
                bargeInCount += 1;
                outbound24kRemainder = Buffer.alloc(0);
                console.log(`[Bridge] Barge-in (#${bargeInCount}) on call_log_id=${callLogId} — clearing ${provider} audio buffer`);

                if (telephonyWs.readyState === WebSocket.OPEN && (streamSid || provider === 'superfone')) {
                  if (provider === 'superfone') {
                    // Only send JSON clear if Superfone wire format was confirmed as JSON media!
                    if (superfoneWireFormat === 'json_media_nested' || superfoneWireFormat === 'json_media_flat') {
                      telephonyWs.send(
                        JSON.stringify({
                          event: 'clear',
                          streamSid: streamSid || undefined,
                          stream_id: streamSid || undefined,
                        })
                      );
                    }
                  } else if (provider === 'twilio') {
                    telephonyWs.send(
                      JSON.stringify({
                        event: 'clear',
                        streamSid,
                      })
                    );
                  } else {
                    telephonyWs.send(
                      JSON.stringify({
                        event: 'clearAudio',
                        streamId: streamSid,
                      })
                    );
                  }
                }

                if (agentTranscriptBuffer.trim()) {
                  turnCounter += 1;
                  const flushedText = agentTranscriptBuffer.trim();
                  agentTranscriptBuffer = '';
                  if (callLogId) {
                    await postStreamEventToLaravel({
                      call_log_id: callLogId,
                      stream_id: streamSid,
                      CallSid: callSid || undefined,
                      barge_in_count: bargeInCount,
                      turns: [
                        {
                          turn_index: turnCounter,
                          speaker: 'ai_agent',
                          text: flushedText,
                          was_interrupted: true,
                          end_ms: Date.now() - callStartedAt,
                        },
                      ],
                    });
                  }
                }
              }

              // 2. Process synthesized 24kHz PCM audio from Gemini -> Twilio 8kHz µ-law (or Plivo 16kHz L16)
              if (content.modelTurn?.parts && telephonyWs.readyState === WebSocket.OPEN) {
                for (const part of content.modelTurn.parts) {
                  if (!part.inlineData?.data) continue;
                  const pcm24k = Buffer.from(part.inlineData.data, 'base64');

                  // Feed silent live call monitor with AI agent's 16kHz voice
                  const mon = ensureAudioMonitor();
                  if (mon) {
                    mon.pushAgentPcm16k(downsample24kTo16k(pcm24k));
                  }

                  if (provider === 'superfone') {
                    if (SUPERFONE_AUDIO_ENCODING === 'pcma' || SUPERFONE_AUDIO_ENCODING === 'mulaw') {
                      const encoded =
                        SUPERFONE_AUDIO_ENCODING === 'pcma'
                          ? downsample24kToAlaw8k(pcm24k, outbound24kRemainder)
                          : downsample24kToUlaw8k(pcm24k, outbound24kRemainder);
                      const outBuf = SUPERFONE_AUDIO_ENCODING === 'pcma' ? encoded.alawOut : encoded.ulawOut;
                      outbound24kRemainder = encoded.remainingBuffer;
                      const FRAME_BYTES = 160; // 20ms @ 8kHz G.711
                      for (let offset = 0; offset < outBuf.length; offset += FRAME_BYTES) {
                        const frame = outBuf.subarray(offset, Math.min(offset + FRAME_BYTES, outBuf.length));
                        sendSuperfoneOutboundFrame(frame);
                      }
                    } else {
                      const pcm16k = downsample24kTo16k(pcm24k);
                      const FRAME_BYTES = 640; // 20ms @ 16kHz PCM16
                      for (let offset = 0; offset < pcm16k.length; offset += FRAME_BYTES) {
                        const frame = pcm16k.subarray(offset, Math.min(offset + FRAME_BYTES, pcm16k.length));
                        sendSuperfoneOutboundFrame(frame);
                      }
                    }
                  } else if (provider === 'twilio') {
                    const { ulawOut, remainingBuffer } = downsample24kToUlaw8k(pcm24k, outbound24kRemainder);
                    outbound24kRemainder = remainingBuffer;

                    // 20ms at 8kHz PCMU = 160 bytes per frame
                    const TWILIO_FRAME_BYTES = 160;
                    for (let offset = 0; offset < ulawOut.length; offset += TWILIO_FRAME_BYTES) {
                      const frame = ulawOut.subarray(offset, Math.min(offset + TWILIO_FRAME_BYTES, ulawOut.length));
                      telephonyWs.send(
                        JSON.stringify({
                          event: 'media',
                          streamSid,
                          media: {
                            payload: frame.toString('base64'),
                          },
                        })
                      );
                    }
                  } else {
                    const pcm16k = downsample24kTo16k(pcm24k);
                    const PLIVO_FRAME_BYTES = 640;
                    for (let offset = 0; offset < pcm16k.length; offset += PLIVO_FRAME_BYTES) {
                      const frame = pcm16k.subarray(offset, Math.min(offset + PLIVO_FRAME_BYTES, pcm16k.length));
                      telephonyWs.send(
                        JSON.stringify({
                          event: 'playAudio',
                          media: {
                            contentType: 'audio/x-l16',
                            sampleRate: 16000,
                            payload: frame.toString('base64'),
                          },
                        })
                      );
                    }
                  }
                }
              }

              // 3. Accumulate Input / Output Transcriptions
              if (content.inputTranscription?.text) {
                customerTranscriptBuffer += content.inputTranscription.text;
              }
              if (content.outputTranscription?.text) {
                agentTranscriptBuffer += content.outputTranscription.text;
              }

              // 4. Flush completed turns to Laravel CRM
              if (content.turnComplete) {
                const turnsToPersist = [];

                if (customerTranscriptBuffer.trim()) {
                  turnCounter += 1;
                  turnsToPersist.push({
                    turn_index: turnCounter,
                    speaker: 'customer',
                    text: customerTranscriptBuffer.trim(),
                    was_interrupted: false,
                    end_ms: Date.now() - callStartedAt,
                  });
                  customerTranscriptBuffer = '';
                }

                if (agentTranscriptBuffer.trim()) {
                  turnCounter += 1;
                  turnsToPersist.push({
                    turn_index: turnCounter,
                    speaker: 'ai_agent',
                    text: agentTranscriptBuffer.trim(),
                    was_interrupted: false,
                    end_ms: Date.now() - callStartedAt,
                  });
                  agentTranscriptBuffer = '';
                }

                if (turnsToPersist.length > 0 && callLogId) {
                  await postStreamEventToLaravel({
                    call_log_id: callLogId,
                    stream_id: streamSid,
                    CallSid: callSid || undefined,
                    barge_in_count: bargeInCount,
                    turns: turnsToPersist,
                  });
                }
              }
            },
            onerror: (err) => {
              sessionDiag.gemini_status = 'error';
              sessionDiag.gemini_error = err?.message || String(err);
              console.error(`[Bridge] Gemini Live error (call_log_id=${callLogId}):`, err);
            },
            onclose: (closeEvt) => {
              if (sessionDiag.gemini_status !== 'error') {
                sessionDiag.gemini_status = `closed:${closeEvt?.code || ''}:${closeEvt?.reason || ''}`;
              }
              console.log(
                `[Bridge] Gemini Live session closed (call_log_id=${callLogId}, code=${closeEvt?.code || ''}, reason=${closeEvt?.reason || ''})`
              );
            },
          },
        });
      } catch (err) {
        sessionDiag.gemini_status = 'init_failed';
        sessionDiag.gemini_error = err?.message || String(err);
        console.error('[Bridge] Failed to initialize Gemini Live session:', err);
      }
    })();

    return geminiConnectPromise;
  };

  // If Superfone or Plivo query params were already supplied at handshake time, pre-warm immediately
  if ((isSuperfonePath || isPlivoPath) && (callLogId || solarLeadId)) {
    ensureAudioMonitor();
    ensureGeminiConnected();
  }

  telephonyWs.on('message', async (rawMessage, isBinary) => {
    try {
      // Support Superfone SFVoPI raw binary PCMA / µ-law / PCM16 frames seamlessly
      if (isBinary && provider === 'superfone') {
        const binBuf = Buffer.isBuffer(rawMessage) ? rawMessage : Buffer.from(rawMessage);
        if (sessionDiag.inbound_samples.length < 4) {
          sessionDiag.inbound_samples.push({ binary: true, bytes: binBuf.length });
        }
        if (superfoneWireFormat === 'unknown') {
          superfoneBinaryMode = true;
          superfoneWireFormat = 'binary';
          sessionDiag.wire_format = 'binary';
          flushPendingSuperfoneOutbound();
        }
        const pcm16kBuf =
          SUPERFONE_AUDIO_ENCODING === 'pcma'
            ? decodeAlaw8kToPcm16k(binBuf)
            : SUPERFONE_AUDIO_ENCODING === 'mulaw'
              ? decodeUlaw8kToPcm16k(binBuf)
              : binBuf;
        const mon = ensureAudioMonitor();
        if (mon) mon.pushCustomerPcm16k(pcm16kBuf);

        const pcm16kBase64 = pcm16kBuf.toString('base64');
        if (geminiSession) {
          geminiSession.sendRealtimeInput({
            audio: { data: pcm16kBase64, mimeType: 'audio/pcm;rate=16000' },
          });
        } else if (preConnectAudioQueue.length < 50) {
          preConnectAudioQueue.push(pcm16kBase64);
        }
        return;
      }

      const rawText = rawMessage.toString();
      if (sessionDiag.inbound_samples.length < 4) {
        sessionDiag.inbound_samples.push({
          binary: false,
          preview: rawText.slice(0, 220),
        });
      }

      const msg = JSON.parse(rawText);
      const evtType = String(msg.event || msg.type || '').toLowerCase();

      switch (evtType) {
        case 'connected': {
          // Twilio sends initial `{ event: 'connected', protocol: 'Call', version: '1.0.0' }`
          if (msg.protocol === 'Call') provider = 'twilio';
          break;
        }

        case 'start': {
          if (msg.start?.streamSid || msg.streamSid) {
            if (!isSuperfonePath) provider = 'twilio';
            streamSid = msg.start?.streamSid || msg.streamSid || '';
            callSid = msg.start?.callSid || '';
            const params = msg.start?.customParameters || {};
            if (params.call_log_id) callLogId = String(params.call_log_id);
            if (params.solar_lead_id) solarLeadId = String(params.solar_lead_id);
            if (params.direction) direction = String(params.direction);
            if (params.resumed) resumed = String(params.resumed);
          } else {
            if (!isSuperfonePath) provider = 'plivo';
            streamSid = msg.start?.streamId || msg.start?.stream_id || msg.streamId || msg.stream_id || '';
            callSid = msg.start?.call_uuid || msg.call_uuid || callSid;
            const extraHdrs = msg.start?.extraHeaders || msg.start?.extra_headers || msg.extra_headers;
            if (extraHdrs && typeof extraHdrs === 'object') {
              if ((extraHdrs['X-Call-Log-Id'] || extraHdrs['x-call-log-id']) && !callLogId) {
                callLogId = String(extraHdrs['X-Call-Log-Id'] || extraHdrs['x-call-log-id']);
              }
              if ((extraHdrs['X-Solar-Lead-Id'] || extraHdrs['x-solar-lead-id']) && !solarLeadId) {
                solarLeadId = String(extraHdrs['X-Solar-Lead-Id'] || extraHdrs['x-solar-lead-id']);
              }
            } else if (typeof extraHdrs === 'string') {
              const pairs = extraHdrs.split(',');
              for (const pair of pairs) {
                const [k, v] = pair.split('=').map((s) => s?.trim());
                if (k === 'call_log_id' && v && !callLogId) callLogId = v;
                if (k === 'solar_lead_id' && v && !solarLeadId) solarLeadId = v;
                if (k === 'resumed' && v) resumed = v;
              }
            }
          }

          sessionDiag.call_log_id = callLogId;
          console.log(`[Bridge] ${provider.toUpperCase()} stream started: streamSid=${streamSid}, callSid=${callSid}, call_log_id=${callLogId}`);
          ensureAudioMonitor();
          await ensureGeminiConnected();
          break;
        }

        case 'audio':
        case 'media': {
          if (provider === 'twilio' && msg.media?.track && msg.media.track !== 'inbound') {
            break;
          }
          const base64Audio = msg.media?.payload || msg.payload || msg.data || msg.audio;
          if (!base64Audio || typeof base64Audio !== 'string') break;

          if (provider === 'superfone' && superfoneWireFormat === 'unknown') {
            if (msg.type === 'audio' || msg.data) {
              superfoneWireFormat = 'json_type_audio';
            } else if (msg.payload && !msg.media) {
              superfoneWireFormat = 'json_media_flat';
            } else {
              superfoneWireFormat = 'json_media_nested';
            }
            sessionDiag.wire_format = superfoneWireFormat;
            flushPendingSuperfoneOutbound();
          }

          const rawBuf = Buffer.from(base64Audio, 'base64');
          const pcm16kBuf =
            provider === 'twilio'
              ? decodeUlaw8kToPcm16k(rawBuf)
              : provider === 'superfone' && SUPERFONE_AUDIO_ENCODING === 'pcma'
                ? decodeAlaw8kToPcm16k(rawBuf)
                : provider === 'superfone' && SUPERFONE_AUDIO_ENCODING === 'mulaw'
                  ? decodeUlaw8kToPcm16k(rawBuf)
                  : rawBuf;
          const pcm16kBase64 = pcm16kBuf.toString('base64');

          // Feed silent live call monitor with customer's 16kHz voice
          const mon = ensureAudioMonitor();
          if (mon) {
            mon.pushCustomerPcm16k(pcm16kBuf);
          }

          if (geminiSession) {
            geminiSession.sendRealtimeInput({
              audio: {
                data: pcm16kBase64,
                mimeType: 'audio/pcm;rate=16000',
              },
            });
          } else {
            if (preConnectAudioQueue.length < 50) {
              preConnectAudioQueue.push(pcm16kBase64);
            }
          }
          break;
        }

        case 'stop': {
          console.log(`[Bridge] ${provider.toUpperCase()} stream stopped: streamSid=${streamSid}`);
          break;
        }

        default:
          break;
      }
    } catch (err) {
      console.error('[Bridge] Error handling WebSocket message:', err.message);
    }
  });

  telephonyWs.on('close', async (closeCode, closeReasonBuf) => {
    const closeReason = closeReasonBuf ? closeReasonBuf.toString() : '';
    sessionDiag.ws_close_code = closeCode;
    sessionDiag.ws_close_reason = closeReason;
    sessionDiag.duration_ms = Date.now() - callStartedAt;
    console.log(
      `[Bridge] ${provider.toUpperCase()} WebSocket disconnected (call_log_id=${callLogId}, code=${closeCode}, reason=${closeReason})`
    );

    const remainingTurns = [];
    if (customerTranscriptBuffer.trim()) {
      turnCounter += 1;
      remainingTurns.push({
        turn_index: turnCounter,
        speaker: 'customer',
        text: customerTranscriptBuffer.trim(),
        was_interrupted: false,
        end_ms: Date.now() - callStartedAt,
      });
    }
    if (agentTranscriptBuffer.trim()) {
      turnCounter += 1;
      remainingTurns.push({
        turn_index: turnCounter,
        speaker: 'ai_agent',
        text: agentTranscriptBuffer.trim(),
        was_interrupted: false,
        end_ms: Date.now() - callStartedAt,
      });
    }

    if (callLogId) {
      await postStreamEventToLaravel(
        {
          call_log_id: callLogId,
          stream_id: streamSid,
          CallSid: callSid || undefined,
          barge_in_count: bargeInCount,
          turns: remainingTurns,
          call_completed: true,
          bridge_diagnostics: sessionDiag,
        },
        provider
      );
    }

    if (audioMonitor) {
      const key = String(callLogId);
      audioMonitor.markClosed(() => {
        if (activeCallMonitors.get(key) === audioMonitor) {
          activeCallMonitors.delete(key);
        }
      });
    }

    try {
      geminiSession?.close?.();
    } catch {
      // Ignore close errors
    }
  });
});

// Start HTTP + WebSocket bridge unless explicitly suppressed for unit tests (PM2-safe)
if (process.env.NO_SERVER_LISTEN !== '1') {
  server.listen(PORT, () => {
    console.log(
      `[Trivedi Sales AI Bridge] Listening on ws://0.0.0.0:${PORT}/superfone-stream (Model: ${GEMINI_LIVE_MODEL})`
    );
  });

  // 10-second autonomous campaign watchdog heartbeat -> Laravel (keeps campaigns dialing even when phone is closed/offline)
  let tickInFlight = false;
  const runCampaignWatchdogTick = async () => {
    if (tickInFlight) return;
    tickInFlight = true;
    try {
      const headers = { 'Content-Type': 'application/json' };
      if (BRIDGE_INTERNAL_SECRET) {
        headers['X-Bridge-Secret'] = BRIDGE_INTERNAL_SECRET;
      }
      await fetch(`${LARAVEL_API_BASE}/public/superfone/campaign-tick`, {
        method: 'POST',
        headers,
      });
    } catch {
      // Silent retry on next interval
    } finally {
      tickInFlight = false;
    }
  };
  const watchdogTimer = setInterval(runCampaignWatchdogTick, CAMPAIGN_TICK_INTERVAL_MS);
  watchdogTimer.unref?.();
}
