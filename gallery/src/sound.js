// Plays a score from score.js with soft synthesized instruments. Sound stays off until asked for.

import { compose } from './score.js';
import { STRUCK, even, hz, partial, ringOf } from './voices.js';

const RATE = 32000;

function strike(ctx, spec, m, long) {
  const f = hz(m);
  const ring = ringOf(f, long);
  // Tails are kept short, so the space between events is silent.
  const n = Math.floor(Math.min(spec.len * ring, long ? 2.6 : 1.6) * RATE);
  const buf = ctx.createBuffer(1, n, RATE), out = buf.getChannelData(0);
  for (const [ratio, level, decay] of spec.parts) {
    const fr = f * ratio;
    const amp = partial(fr, level);
    if (!amp) continue;
    const k = Math.exp(-1 / (decay * ring * RATE));
    const w = (2 * Math.PI * fr) / RATE;
    const end = Math.min(n, Math.floor(decay * ring * RATE * 7));
    let e = amp;
    if (spec.drop) {
      for (let i = 0, ph = 0; i < end; i++, e *= k) { out[i] += e * Math.sin(ph); ph += w * (1 + spec.drop * Math.exp(-i / (0.012 * RATE))); }
    } else {
      const c = 2 * Math.cos(w);
      for (let i = 0, s0 = 0, s1 = -Math.sin(w); i < end; i++, e *= k) { out[i] += e * s0; const s = c * s0 - s1; s1 = s0; s0 = s; }
    }
  }
  const a = Math.floor(spec.attack * RATE), tail = Math.floor(0.6 * n);
  for (let i = 0; i < a; i++) out[i] *= 0.5 - 0.5 * Math.cos((Math.PI * i) / a);
  for (let i = 0; i < tail; i++) out[n - 1 - i] *= (i / tail) ** 2;
  return buf;
}

// A warm room: decaying noise that darkens over time.
function room(ctx) {
  const sr = ctx.sampleRate, n = Math.floor(sr * 1.8), buf = ctx.createBuffer(2, n, sr);
  let seed = 7;
  for (let c = 0; c < 2; c++) {
    const d = buf.getChannelData(c);
    let lp = 0;
    for (let i = Math.floor(sr * 0.02); i < n; i++) {
      seed = (seed * 16807) % 2147483647;
      const t = i / sr;
      lp += (0.5 * Math.exp(-t * 1.2) + 0.12) * ((seed / 1073741824) - 1 - lp);
      d[i] = lp * Math.exp(-t * 3.4) * Math.min(1, (t - 0.02) / 0.03, (1.8 - t) / 0.4);
    }
  }
  return buf;
}

export function createSynth(ctx, dest = ctx.destination) {
  const gain = (v, to) => { const g = ctx.createGain(); g.gain.value = v; if (to) g.connect(to); return g; };
  const filter = (type, f, to, q = 0.5) => { const b = ctx.createBiquadFilter(); b.type = type; b.frequency.value = f; b.Q.value = q; b.connect(to); return b; };

  const limit = ctx.createDynamicsCompressor();
  Object.entries({ threshold: -9, knee: 6, ratio: 8, attack: 0.004, release: 0.25 }).forEach(([k, v]) => { limit[k].value = v; });
  limit.connect(gain(0.85, dest));
  const master = filter('highpass', 70, filter('lowpass', 6500, gain(1.8, limit)));
  const verb = ctx.createConvolver();
  verb.buffer = room(ctx);
  verb.connect(gain(0.9, master));
  const send = filter('highpass', 220, verb);

  const cache = new Map();
  const wave = ctx.createPeriodicWave(new Float32Array(6), Float32Array.of(0, 1, 0.5, 0.25, 0.12, 0.06));
  const noise = ctx.createBuffer(1, ctx.sampleRate * 2, ctx.sampleRate);
  noise.getChannelData(0).forEach((_, i, a) => { a[i] = Math.random() * 2 - 1; });

  // A bus holds one stretch of playback, so a pause or seek can fade it out cleanly.
  function bus() {
    const dry = gain(1, master), wet = gain(1, send);
    const oscs = new Set();
    const out = (pan, space, level) => {
      const g = gain(level);
      const p = ctx.createStereoPanner();
      p.pan.value = pan;
      g.connect(p); p.connect(dry); p.connect(gain(space, wet));
      return { g };
    };
    const osc = (f, to, t, end, type = wave, detune = 0) => {
      const o = ctx.createOscillator();
      if (typeof type === 'string') o.type = type; else o.setPeriodicWave(type);
      o.frequency.value = f; o.detune.value = detune;
      o.connect(to); o.start(t); o.stop(end);
      oscs.add(o); o.onended = () => oscs.delete(o);
      return o;
    };
    const env = (param, t, up, peak, hold, down) => {
      param.setValueAtTime(0, t);
      param.linearRampToValueAtTime(peak, t + up);
      param.setValueAtTime(peak, t + up + hold);
      param.setTargetAtTime(0, t + up + hold, down / 4);
      return t + up + hold + down * 1.5;
    };

    function note(n, t, len = 0.5) {
      const tilt = even(n.m);
      const spec = STRUCK[n.v];
      if (spec) {
        const id = `${n.v}${n.m}${n.long ? 'L' : ''}`;
        if (!cache.has(id)) cache.set(id, strike(ctx, spec, n.m, n.long));
        const src = ctx.createBufferSource();
        src.buffer = cache.get(id);
        src.connect(out(n.pan, spec.space, n.g * spec.level * tilt * 0.26).g);
        src.start(t);
        oscs.add(src); src.onended = () => oscs.delete(src);
        return;
      }
      const f = hz(n.m), peak = n.g * tilt * 0.09;
      const { g } = out(n.pan, 0.6, 0);
      if (n.v === 'rise') {
        // A breath that gathers into the moment of contact.
        g.gain.setValueAtTime(0, t);
        g.gain.linearRampToValueAtTime(peak * 0.35, t + len * 0.5);
        g.gain.linearRampToValueAtTime(peak * 1.3, t + len);
        g.gain.setTargetAtTime(0, t + len, 0.08);
        const lp = filter('lowpass', 400, g);
        lp.frequency.setValueAtTime(400, t); lp.frequency.exponentialRampToValueAtTime(1800, t + len);
        osc(f, lp, t, t + len + 0.6); osc(f * 1.5, gain(0.5, lp), t, t + len + 0.6, 'sine');
      } else {
        const end = env(g.gain, t, len * 0.35, peak * 0.5, 0, len + 0.4);
        const src = ctx.createBufferSource();
        src.buffer = noise; src.loop = true;
        const bp = filter('bandpass', 1400, g, 0.8);
        bp.frequency.setValueAtTime(1400, t); bp.frequency.exponentialRampToValueAtTime(400, t + len + 0.3);
        src.connect(bp); src.start(t); src.stop(end);
        oscs.add(src); src.onended = () => oscs.delete(src);
      }
    }

    function close() {
      const t = ctx.currentTime;
      for (const g of [dry, wet]) g.gain.setTargetAtTime(0, t, 0.06);
      for (const o of oscs) { try { o.stop(t + 0.4); } catch { /* already stopped */ } }
      setTimeout(() => { dry.disconnect(); wet.disconnect(); }, 600);
    }
    return { note, close };
  }
  return { bus };
}

// ---------- One shared switch for every player ----------

// Slider position 0 to 100. The default plays at the mix's own level; the top adds about 2 dB.
const LEVEL = 80;
let on = false, volume = LEVEL, ctx, synth, out, now = null;
const watchers = new Set();
export const soundOn = () => on;
export const soundVolume = () => volume;
export const watchSound = (f) => watchers.add(f);
const loudness = () => (volume <= LEVEL ? (volume / LEVEL) ** 2 : 1 + (0.3 * (volume - LEVEL)) / (100 - LEVEL));

export function setVolume(v) {
  volume = v;
  out?.gain.setTargetAtTime(loudness(), ctx.currentTime, 0.02);
  watchers.forEach((f) => f(on));
}

export function setSound(v, chime) {
  on = v;
  if (on) {
    if (!ctx) {
      ctx = new AudioContext({ latencyHint: 'interactive' });
      out = ctx.createGain();
      out.gain.value = loudness();
      out.connect(ctx.destination);
      synth = createSynth(ctx, out);
    }
    if (!volume) setVolume(LEVEL);
    ctx.resume();
    if (chime) {
      const b = synth.bus(), t = ctx.currentTime + 0.03;
      [62, 69, 76].forEach((m, i) => b.note({ v: 'keys', m, g: 0.28, pan: (i - 1) * 0.3 }, t + i * 0.08));
      b.note({ v: 'bell', m: 86, g: 0.16, pan: 0 }, t + 0.26);
    }
  } else hush();
  watchers.forEach((f) => f(on));
}

// Stop the music. With `ring`, let the last notes die away.
export function hush(ring) {
  if (now && !ring) now.bus.close();
  now = null;
}

export const scoreFor = (scene) => (scene.score ||= compose(scene));

// Called every frame with the scene time and the playback rate. Schedules a little ahead.
export function follow(scene, t, rate) {
  if (!on) return;
  try { schedule(scene, t, rate); } catch (e) { console.error(e); setSound(false); } // a sound fault must not stop the picture
}

function schedule(scene, t, rate) {
  const score = scoreFor(scene);
  if (now && (now.score !== score || now.rate !== rate || Math.abs(now.t0 + (ctx.currentTime - now.c0) * rate - t) > 0.25)) hush();
  if (!now) {
    const i = score.notes.findIndex((n) => n.t >= t - 0.02);
    now = { score, rate, t0: t, c0: ctx.currentTime + 0.03, bus: synth.bus(), i: i < 0 ? score.notes.length : i };
  }
  const at = (s) => Math.max(ctx.currentTime, now.c0 + (s - now.t0) / rate);
  const ahead = t + 0.2 * rate;
  for (; now.i < score.notes.length && score.notes[now.i].t < ahead; now.i++) {
    const n = score.notes[now.i];
    now.bus.note(n, at(n.t) + n.dt, n.len && n.len / rate);
  }
}
