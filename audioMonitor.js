/**
 * Silent Live Call Audio Monitor (16kHz Mono PCM16 Mixer -> 1.5s WAV Chunks).
 * Pure Node.js with zero external dependencies.
 */

function encodePcm16ToWav(pcm16Buffer, sampleRate = 16000) {
  const dataLen = pcm16Buffer.length;
  const header = Buffer.alloc(44);
  header.write('RIFF', 0, 'ascii');
  header.writeUInt32LE(36 + dataLen, 4);
  header.write('WAVE', 8, 'ascii');
  header.write('fmt ', 12, 'ascii');
  header.writeUInt32LE(16, 16); // PCM fmt chunk size
  header.writeUInt16LE(1, 20); // AudioFormat = PCM
  header.writeUInt16LE(1, 22); // Mono
  header.writeUInt32LE(sampleRate, 24);
  header.writeUInt32LE(sampleRate * 2, 28); // ByteRate
  header.writeUInt16LE(2, 32); // BlockAlign
  header.writeUInt16LE(16, 34); // BitsPerSample
  header.write('data', 36, 'ascii');
  header.writeUInt32LE(dataLen, 40);
  return Buffer.concat([header, pcm16Buffer]);
}

class LiveCallAudioMonitor {
  constructor(callLogId, options = {}) {
    this.callLogId = String(callLogId);
    this.sampleRate = options.sampleRate || 16000;
    this.chunkDurationMs = options.chunkDurationMs || 1500;
    this.samplesPerChunk = Math.floor((this.sampleRate * this.chunkDurationMs) / 1000);
    this.maxChunks = options.maxChunks || 10;

    this.customerBuffers = [];
    this.customerBytes = 0;
    this.agentBuffers = [];
    this.agentBytes = 0;

    this.seq = 0;
    this.chunks = [];
    this.active = true;
    this.cleanupTimer = null;

    if (options.autoFlush !== false) {
      this.flushTimer = setInterval(() => {
        this.flushChunk(false);
      }, this.chunkDurationMs);
      this.flushTimer.unref?.();
    } else {
      this.flushTimer = null;
    }
  }

  pushCustomerPcm16k(pcmBuf) {
    if (!this.active || !pcmBuf || pcmBuf.length === 0) return;
    this.customerBuffers.push(pcmBuf);
    this.customerBytes += pcmBuf.length;
    this._capQueue(this.customerBuffers, 'customerBytes');
  }

  pushAgentPcm16k(pcmBuf) {
    if (!this.active || !pcmBuf || pcmBuf.length === 0) return;
    this.agentBuffers.push(pcmBuf);
    this.agentBytes += pcmBuf.length;
    this._capQueue(this.agentBuffers, 'agentBytes');
  }

  _capQueue(list, bytesKey) {
    const maxBytes = this.samplesPerChunk * 2 * 3; // cap ~4.5s backlog
    while (this[bytesKey] > maxBytes && list.length > 1) {
      const dropped = list.shift();
      this[bytesKey] -= dropped.length;
    }
  }

  _consumeSamples(list, bytesKey, maxSamples) {
    const out = new Int16Array(maxSamples);
    if (this[bytesKey] === 0) return { samples: out, readCount: 0 };

    const combined = Buffer.concat(list);
    list.length = 0;
    const availSamples = Math.floor(combined.length / 2);
    const takeSamples = Math.min(availSamples, maxSamples);

    for (let i = 0; i < takeSamples; i++) {
      out[i] = combined.readInt16LE(i * 2);
    }

    const leftoverBytes = combined.length - takeSamples * 2;
    if (leftoverBytes > 0) {
      const rem = combined.subarray(takeSamples * 2);
      list.push(rem);
      this[bytesKey] = rem.length;
    } else {
      this[bytesKey] = 0;
    }

    return { samples: out, readCount: takeSamples };
  }

  flushChunk(forcePartial = false) {
    if (this.customerBytes === 0 && this.agentBytes === 0) {
      return null;
    }

    const cust = this._consumeSamples(this.customerBuffers, 'customerBytes', this.samplesPerChunk);
    const agent = this._consumeSamples(this.agentBuffers, 'agentBytes', this.samplesPerChunk);
    const effectiveSamples = forcePartial
      ? Math.max(cust.readCount, agent.readCount)
      : this.samplesPerChunk;

    if (effectiveSamples < 1600) {
      return null;
    }

    const mixedBuf = Buffer.alloc(effectiveSamples * 2);
    for (let i = 0; i < effectiveSamples; i++) {
      const sum = cust.samples[i] + agent.samples[i];
      const clamped = sum > 32767 ? 32767 : sum < -32768 ? -32768 : sum;
      mixedBuf.writeInt16LE(clamped, i * 2);
    }

    const wavBuf = encodePcm16ToWav(mixedBuf, this.sampleRate);
    this.seq += 1;
    const entry = {
      seq: this.seq,
      duration_ms: Math.round((effectiveSamples / this.sampleRate) * 1000),
      wav_base64: wavBuf.toString('base64'),
    };

    this.chunks.push(entry);
    if (this.chunks.length > this.maxChunks) {
      this.chunks.shift();
    }
    return entry;
  }

  getChunksAfter(afterSeq = 0) {
    const filtered = this.chunks.filter((c) => c.seq > afterSeq);
    return {
      active: this.active,
      latest_seq: this.seq,
      chunks: filtered,
    };
  }

  markClosed(onExpire) {
    if (!this.active) return;
    if (this.flushTimer) {
      clearInterval(this.flushTimer);
      this.flushTimer = null;
    }
    this.flushChunk(true);
    this.active = false;
    this.cleanupTimer = setTimeout(() => {
      onExpire?.();
    }, 20000);
    this.cleanupTimer.unref?.();
  }
}

module.exports = {
  encodePcm16ToWav,
  LiveCallAudioMonitor,
};
