// Turns a recorded scene (decoded by player.js) into music, so every animation gets sound.
// listen() finds what happens on screen; compose() voices it. Times are scene seconds.

import { energy } from './voices.js';

const clamp = (v, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, v));
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const mean = (xs, f) => xs.reduce((s, x) => s + f(x), 0) / xs.length;

// ---------- What is on screen ----------

function outline(shape) {
  if (shape.outline) return shape.outline;
  const p = shape.pts, n = (p.length / 2 - 1) / 2, e = p.length - 2;
  let area = 0, straight = true;
  for (let i = 0; i < e; i += 4) {
    area += p[i] * p[i + 5] - p[i + 4] * p[i + 1];
    if (Math.abs(2 * p[i + 2] - p[i] - p[i + 4]) > 0.004 || Math.abs(2 * p[i + 3] - p[i + 1] - p[i + 5]) > 0.004) straight = false;
  }
  return (shape.outline = { n, area: Math.abs(area) / 2, straight, closed: Math.hypot(p[0] - p[e], p[1] - p[e + 1]) < 0.02 });
}

// good: gold or green, the colors of success. bad: red. cool: any other vivid color.
function tone([r, g, b]) {
  const hi = Math.max(r, g, b), c = hi - Math.min(r, g, b);
  if (c < 45) return 'plain';
  const hue = (60 * (hi === r ? (g - b) / c : hi === g ? 2 + (b - r) / c : 4 + (r - g) / c) + 360) % 360;
  return hue < 25 || hue > 330 ? 'bad' : hue < 150 ? 'good' : 'cool';
}

function look(st) {
  if (st.look) return st.look;
  const fa = st.fill[3] / 255, sa = st.sw > 0.01 && !st.behind ? st.stroke[3] / 255 : 0;
  const o = outline(st.shape), p = st.shape.pts, size = Math.max(st.w, st.h);
  const color = fa >= sa * 0.5 && fa > 0 ? st.fill : st.stroke;
  const light = (c, a) => (a * Math.max(c[0], c[1], c[2])) / 255;
  const at = (i) => ({ x: st.x + p[i] * st.w, y: st.y + p[i + 1] * st.h });
  let kind = 'text';
  if (!st.shape.breaks.size) {
    if (!o.closed && sa > 0 && fa < 0.05) kind = 'line';
    else if (o.n <= 8 || (o.n <= 16 && (o.straight || o.area > 0.6)) || (sa > 0 && o.area > 0.55) || (o.straight && size > 1.2)) kind = 'shape';
  }
  const ends = kind === 'line' ? [at(0), at(p.length - 2)] : null;
  return (st.look = {
    st, kind, size, color, tone: tone(color), ends,
    x: st.x + st.w / 2, y: st.y + st.h / 2,
    seen: Math.max(fa, sa) > 0.03 && size > 0.02,
    weight: Math.max(light(st.fill, fa), light(st.stroke, sa) * clamp(0.5 + st.sw / 8, 0.5, 1.5)),
    len: ends ? Math.max(dist(...ends), size) : 0,
  });
}

const gap = (a, b) => Math.hypot(Math.max(0, Math.abs(a.x - b.x) - (a.st.w + b.st.w) / 2), Math.max(0, Math.abs(a.y - b.y) - (a.st.h + b.st.h) / 2));
const near = (pt, s, r) => Math.abs(pt.x - s.x) < s.st.w / 2 + r && Math.abs(pt.y - s.y) < s.st.h / 2 + r;

// A line connects when each end rests on a different small shape, or meets another line.
function joins(l, others) {
  if (l.len < 0.35) return false;
  const hold = (pt) => {
    for (const o of others) {
      if (o === l) continue;
      if (o.kind === 'shape' && o.size < 3 && near(pt, o, 0.22) && !(near(l.ends[0], o, 0) && near(l.ends[1], o, 0))) return o;
    }
    for (const o of others) if (o !== l && o.kind === 'line' && o.len > 0.35 && o.ends.some((q) => dist(q, pt) < 0.08)) return o;
    return null;
  };
  const a = hold(l.ends[0]), b = a && hold(l.ends[1]);
  return !!b && a !== b;
}

// Fraction of a tween's time at which its easing reaches `level`.
function when(c, level) {
  for (let i = 1; i < c.length; i++) if (c[i] >= level) return (i - 1 + clamp((level - c[i - 1]) / (c[i] - c[i - 1] || 1))) / (c.length - 1);
  return 1;
}

function classify(d, chain) {
  const [i, , t0, , cv, ca, cb] = chain[0];
  const last = chain[chain.length - 1];
  const a = look(d.states[i]), b = look(d.states[last[1]]);
  const c = d.curves[cv], span = (last[3] - t0) / 1000;
  const ev = (kind, at, more) => ({ kind, a, b: kind === 'vanish' ? a : b, t: t0 / 1000 + at * span, t0: t0 / 1000, span, ...more });
  if (cb !== undefined && chain.length === 1) {
    const lo = d.curves[ca], hi = d.curves[cb];
    if (hi[hi.length - 1] - lo[lo.length - 1] < 0.5) return hi[0] - lo[0] > 0.5 ? ev('vanish', 0.3) : ev('flash', 0.45);
    return b.kind === 'line' ? ev('draw', when(hi, 0.92)) : ev('appear', when(hi, 0.25));
  }
  if (chain.length > 1) return b.seen ? ev('appear', 0.4) : null;
  if (c[c.length - 1] < 0.5 && Math.max(...c) > 0.5) return ev('flash', when(c, 0.9), { b: a });
  if (!a.seen) return b.seen ? ev('appear', when(c, 0.3)) : null;
  if (!b.seen) return ev('vanish', when(c, 0.3));
  const moved = dist(a, b), grow = b.size / a.size;
  if (moved > 0.25) return ev('move', when(c, 0.9));
  const shift = Math.hypot(a.color[0] - b.color[0], a.color[1] - b.color[1], a.color[2] - b.color[2]);
  const gain = b.weight - a.weight;
  if (grow > 1.12 || grow < 0.88 || (a.st.shape !== b.st.shape && b.kind !== 'text' && moved + Math.abs(a.st.w - b.st.w) + Math.abs(a.st.h - b.st.h) > 0.1) || (a.st.shape !== b.st.shape && b.kind === 'text'))
    return ev('morph', when(c, 0.6), { up: grow >= 1 && gain > -0.1, lit: gain > 0.12 || (shift > 60 && b.tone !== 'plain') });
  if (shift < 40 && Math.abs(gain) < 0.08) return null;
  return ev(gain < -0.1 || (b.tone === 'plain' && a.tone !== 'plain' && gain < 0.1) ? 'dim' : 'tint', when(c, 0.5));
}

// Merge letters into words, and things that move or vanish together into one gesture.
function gather(evs) {
  const out = [];
  for (const e of evs) {
    const dx = e.b.x - e.a.x, dy = e.b.y - e.a.y;
    const g = out.find((g) => {
      if (g.kind !== e.kind || Math.abs(g.t0 - e.t0) > (e.b.kind === 'text' ? 0.5 : 0.06)) return false;
      if (e.kind === 'vanish' || e.kind === 'dim') return true;
      if (e.kind === 'move') return Math.hypot(g.dx - dx, g.dy - dy) < 0.15 && (e.b.kind === 'text' || g.text || gap(g.box, e.b) < 1.5);
      if (e.b.kind === 'text' || g.text) return (e.b.kind === 'text' || e.b.size < 0.8) && (g.text || g.box.size < 0.8) && gap(g.box, e.b) < 0.45;
      if (e.b.kind === 'line' && e.b.len < 0.35 && g.box.kind === 'line' && g.box.len < 0.35) return true;
      return g.box.tone === e.b.tone && dist(g.box, e.b) < 0.12;
    });
    if (!g) { out.push({ ...e, dx, dy, n: 1, box: e.b, text: e.b.kind === 'text', tones: { [e.b.tone]: 1 } }); continue; }
    g.n++;
    g.text ||= e.b.kind === 'text';
    g.tones[e.b.tone] = (g.tones[e.b.tone] || 0) + 1;
    g.t = Math.min(g.t, e.t);
    const x0 = Math.min(g.box.x - g.box.st.w / 2, e.b.x - e.b.st.w / 2), x1 = Math.max(g.box.x + g.box.st.w / 2, e.b.x + e.b.st.w / 2);
    const y0 = Math.min(g.box.y - g.box.st.h / 2, e.b.y - e.b.st.h / 2), y1 = Math.max(g.box.y + g.box.st.h / 2, e.b.y + e.b.st.h / 2);
    g.box = { ...g.box, x: (x0 + x1) / 2, y: (y0 + y1) / 2, size: Math.max(x1 - x0, y1 - y0), st: { w: x1 - x0, h: y1 - y0 }, weight: Math.max(g.box.weight, e.b.weight) };
  }
  for (const g of out) {
    const vivid = ['good', 'bad', 'cool'].filter((k) => g.tones[k] >= g.n * 0.3).sort((p, q) => g.tones[q] - g.tones[p]);
    g.tone = vivid[0] || 'plain';
  }
  return out;
}

const RESULT = [
  [/(^|[.!?] )(so|thus|therefore|hence)\b/i, 3],
  [/\b(conjecture|rule|claim|guess)\b[^.]*\b(is (true|false)|fails|holds|breaks)\b|\bproof shows\b|\b(is|are) (false|disproved)\b/i, 3],
  [/(^|[.!?] )(then|but|that)\b|\b(answers?|best possible|exactly|holds|forces|too (low|high))\b/i, 1.5],
  [/\b(unknown|was known|second proof|does not (settle|cover|check))\b/i, -2],
];
// Narration that frames what follows. Used only for scenes without marks.
const WON = /\b(suffices?|succeeds?|works|is allowed|allowed|found|finds?|finished|complete[sd]?|cancels?|fits?|matches|covers?|reaches|lands?|joins?|connects?|the answer|the result|exactly|always)\b/i;
const LOST = /\b(cannot|can't|fails?|failed|forbidden|not allowed|impossible|too few|too many|stuck|blocked|breaks? down|overlap|gap|trouble|stop us|at most|only room|room for only|would)\b/i;
const SETUP = /\b(think of|suppose|take|start|consider|imagine|this is|is called|we call|here is|here are|first question|second question|conjectured|guessed|asked|predicted)\b/i;

// Continuous motion recorded in short steps becomes one flowing gesture.
function flow(d, segs) {
  const t0 = segs[0][0] / 1000, end = (segs[segs.length - 1][0] + segs[segs.length - 1][1]) / 1000;
  const path = [];
  for (const [s, , l] of segs) {
    const pts = d.lists[l].filter((id) => id < 0).map((id) => d.items[-1 - id][0]).filter((tw) => tw[0] !== tw[1]).map((tw) => look(d.states[tw[1]])).filter((b) => b.seen);
    if (pts.length) path.push({ t: s / 1000, x: mean(pts, (p) => p.x), y: mean(pts, (p) => p.y), top: Math.max(...pts.map((p) => p.y + p.st.h / 2)), tone: pts[0].tone });
  }
  return path.length ? [{ kind: 'flow', t: t0, t0, span: end - t0, path, box: { ...path[0], size: 1, weight: 1, st: { w: 1, h: 1 } }, tone: path[0].tone, n: 1 }] : [];
}

export function listen(d) {
  const beats = [];
  const segs = d.segments;
  const busy = (s) => d.lists[s[2]].some((id) => id < 0);
  const short = (s) => s && s[1] > 0 && s[1] < 100 && busy(s);
  for (let k = 0; k < segs.length; k++) {
    const [start, dur, l] = segs[k];
    if (!dur || !busy(segs[k])) continue;
    const t = start / 1000;
    let j = k;
    while (short(segs[j])) j++;
    if (j - k >= 4) { beats.push({ t, span: (segs[j - 1][0] + segs[j - 1][1]) / 1000 - t, evs: flow(d, segs.slice(k, j)) }); k = j - 1; continue; }

    const evs = [], still = [];
    for (const id of d.lists[l]) {
      const e = id < 0 ? classify(d, d.items[-1 - id]) : null;
      if (e) evs.push(e);
      else still.push(look(d.states[id < 0 ? d.items[-1 - id][0][1] : id]));
    }
    const after = [...still, ...evs.filter((e) => e.kind !== 'vanish').map((e) => e.b)].filter((s) => s.seen && s.kind !== 'text');
    const born = evs.filter((e) => e.kind === 'appear' || e.kind === 'draw');
    const gone = evs.filter((e) => e.kind === 'vanish');
    for (const e of evs) {
      const b = e.b;
      if (b.kind === 'line' && (e.kind === 'draw' || e.kind === 'appear' || e.kind === 'move' || e.kind === 'morph')) {
        const fresh = e.kind === 'draw' || e.kind === 'appear' || e.a.ends && b.ends.some((q, i) => dist(q, e.a.ends[i]) > 0.2);
        // Replacing a whole drawing in place is a repaint.
        const swap = e.kind === 'appear' && gone.some((g) => g.b.kind === 'line' && dist(g.b, b) < 0.05 && Math.abs(g.b.len - b.len) < 0.05);
        if (fresh && !swap && joins(b, after)) e.reward = 'connect';
      } else if (e.kind === 'move' && b.kind === 'shape' && b.tone !== 'bad' && e.span >= 0.5) {
        const land = still.find((s) => s.seen && s.kind === 'shape' && s.size < 4 && dist(s, e.a) > 0.8 && (dist(s, b) < 0.2 || (gap(s, b) < 0.06 && gap(s, e.a) > 0.5)));
        if (land) e.reward = 'connect';
      }
      if (!e.reward && b.kind !== 'text' && (e.kind === 'tint' || (e.kind === 'morph' && e.lit)) && b.tone === 'good') e.reward = 'match';
    }
    for (const e of evs) { e.t += t; e.t0 += t; }
    const gs = gather(evs.sort((p, q) => p.t0 - q.t0));
    const live = gs.filter((g) => weightOf(g) > 0);
    for (const g of gs) {
      if (g.kind === 'flash') g.reward = 'match';
      else if (g.text && (g.kind === 'appear' || g.kind === 'tint' || g.kind === 'morph') && g.tone === 'good' && live.length < 12) g.reward = 'match';
      else if (g.text && g.kind === 'move' && Math.hypot(g.dx, g.dy) > 0.8 && born.some((e) => e.b.kind === 'text' && dist(e.b, g.box) < 1.5)) g.reward = 'connect';
      if (g.reward && g.tone === 'bad') g.reward = 'snag';
      if (g.reward === 'connect' && g.kind === 'appear') g.t = g.t0 + g.span * 0.6;
    }
    // A whole network fading in at once is scenery. A few deliberate links are a connection.
    const links = gs.filter((g) => g.reward === 'connect');
    for (const g of links) if (g.kind === 'appear' && g.tone !== 'good' && (links.length > 8 || (g.tone === 'plain' && (links.length > 4 || gone.length > 4)))) delete g.reward;
    for (const g of gs) if (g.reward) g.worth = g.kind === 'flash' ? 3 : g.tone === 'good' ? 2.2 : g.kind === 'appear' ? (g.tone === 'plain' ? 1 : 1.5) : 2;
    if (gs.length) beats.push({ t, span: dur / 1000, evs: gs, red: evs.some((e) => e.b.tone === 'bad' && e.kind !== 'vanish' && e.kind !== 'dim') });
  }
  return beats;
}

function weightOf(e) {
  const base = { appear: 1, draw: 1, move: 0.9, morph: 0.8, tint: 0.8, flash: 1.2, flow: 0.5 }[e.kind] || 0;
  return base * (e.text ? 0.75 : 1) * (e.tone === 'plain' ? 0.8 : e.tone === 'good' ? 1.3 : 1.05) * clamp(0.5 + e.box.weight, 0.5, 1.3);
}
const liveOf = (b) => b.evs.filter((e) => weightOf(e) > 0);

// ---------- Which moments matter ----------

const plain = (s) => String(s).toLowerCase().replace(/\s+/g, ' ').trim();
const MARKS = ['small', 'payoff', 'connect', 'big', 'fail', 'finale'];

// The steps shown under each sentence of narration.
export function steps(d, beats = listen(d)) {
  const lines = d.lines?.length ? d.lines : [{ text: '', time: 0 }];
  return lines.map((l, i) => {
    const until = lines[i + 1]?.time ?? Infinity;
    const all = beats.filter((b) => (i === 0 || b.t >= l.time - 0.05) && b.t < until - 0.05);
    return { ...l, until, all, beats: all.filter((b) => liveOf(b).length) };
  });
}

/**
 * Reads a scene's marks, such as { payoff: ["Each chosen point +8.4"], fail: [...], finale: "The network needs" }.
 * Each names a sentence by some of its words, then optionally seconds after that sentence starts.
 * A sentence with nothing moving under it takes a mark without an offset.
 */
export function readMarks(d, marks, beats = listen(d)) {
  const lines = steps(d, beats), out = [], errors = [];
  for (const [kind, list] of Object.entries(marks || {})) {
    if (!MARKS.includes(kind)) { errors.push(`unknown sound mark "${kind}". Use ${MARKS.join(', ')}`); continue; }
    for (const mark of [].concat(list)) {
      const [, words, offsets] = /^(.*?)((?:\s+\+\d+(?:\.\d+)?)*)\s*$/.exec(String(mark));
      const hits = lines.filter((l) => plain(l.text).includes(plain(words)));
      if (hits.length !== 1) { errors.push(`sound mark "${mark}" matches ${hits.length} sentences; it needs exactly one`); continue; }
      const l = hits[0];
      for (const o of offsets.trim() ? offsets.trim().split(/\s+/) : [null]) {
        let b = l.beats[0];
        if (o) {
          const t = l.time + Number(o);
          b = l.all.reduce((p, q) => (!p || Math.abs(q.t - t) < Math.abs(p.t - t) ? q : p), null);
          if (!b || Math.abs(b.t - t) > 0.3) { errors.push(`sound mark "${mark}": no step starts ${o}s after that sentence`); continue; }
        }
        out.push({ kind, b, t: b ? b.t : l.time });
      }
    }
  }
  if (out.filter((m) => m.kind === 'finale').length > 1) errors.push('a scene takes one finale mark');
  return { marks: out.sort((p, q) => p.t - q.t), errors };
}

// The moment the result lands: under the closing sentence that states it, as its first reveal appears.
function climax(d, beats) {
  const live = beats.filter((b) => liveOf(b).some((e) => e.kind !== 'flow'));
  const from = d.chapters?.length > 1 ? d.chapters[d.chapters.length - 1].time - 0.05 : d.duration * 0.7;
  const lines = (d.lines || []).filter((l) => l.time >= from);
  if (!lines.length) { const b = live[live.length - 1]; return b ? { b, t: b.t } : { t: Math.max(0, d.duration - 3) }; }
  let best, top = -Infinity;
  lines.forEach((l, i) => {
    const until = lines[i + 1]?.time ?? Infinity;
    const b = live.find((x) => x.t >= l.time - 0.05 && x.t < until - 0.05);
    const s = RESULT.reduce((acc, [re, w]) => acc + (re.test(l.text) ? w : 0), 0) + (b ? 1 : 0) + (i / lines.length) * 1.2;
    if (s > top) { top = s; best = b && b.t - l.time < 2 ? { b, t: b.t } : { t: l.time }; }
  });
  return best;
}

// Without marks, rank every candidate in the scene and keep the strongest few, well apart.
function guess(d, beats, finAt) {
  const lines = steps(d, beats), all = lines.flatMap((l) => l.beats);
  // Red that shows up all the time is a category, not a failure.
  const redMeansFail = all.filter((b) => b.red).length < all.length * 0.3;
  const first = d.chapters?.length > 2 ? d.chapters[1].time : d.duration * 0.15;
  const cands = [], out = [];
  for (const l of lines) {
    const lost = LOST.test(l.text), won = WON.test(l.text) && !lost;
    l.beats.forEach((b, i) => {
      if (b.t > finAt - 2.5 || b.evs[0].kind === 'flow') return;
      const live = liveOf(b);
      if (redMeansFail && b.red) { out.push({ kind: 'fail', b, t: b.t }); return; }
      const prizes = live.filter((e) => e.reward === 'connect' || e.reward === 'match');
      const tall = Math.max(0, ...live.filter((e) => e.text && e.kind === 'appear' && e.tone !== 'plain').map((e) => e.box.st.h));
      const next = all[all.indexOf(b) + 1];
      const rest = (next ? next.t : d.duration) - (b.t + b.span);
      let s = (prizes.length ? Math.max(...prizes.map((e) => e.worth)) : 0) + (tall > 0.7 ? 1.5 : 0);
      if (!s) return;
      s += (won ? 1 : 0) - (lost ? 1.5 : 0) - (SETUP.test(l.text) ? 1 : 0) - (b.t < first ? 1 : 0);
      s += (i === l.beats.length - 1 ? 0.7 : 0) + clamp(rest / 2, 0, 1) * 0.6;
      const kind = prizes.filter((e) => e.reward === 'connect').length > prizes.length / 2 ? 'connect' : 'payoff';
      if (s >= 2.8) cands.push({ kind, b, t: b.t, s });
    });
  }
  const room = Math.max(2, Math.round(finAt / 14));
  const kept = [];
  for (const c of cands.sort((p, q) => q.s - p.s)) if (kept.length < room && kept.every((k) => Math.abs(k.t - c.t) > 5)) kept.push(c);
  return [...out, ...kept].sort((p, q) => p.t - q.t);
}

// ---------- Music ----------

// Semitones above the key. No two notes of a chord's scale sit a semitone apart, so any overlap is consonant.
// `tones` are the notes of the scale that belong to the chord, where a melody can come to rest.
const CHORDS = {
  I: { root: 0, pad: [4, 7, 14], scale: [0, 2, 4, 7, 9], tones: [0, 4, 7] },
  vi: { root: 9, pad: [12, 16, 19], scale: [0, 2, 4, 7, 9], tones: [9, 0, 4] },
  IV: { root: 5, pad: [9, 12, 16, 19], scale: [0, 2, 4, 7, 9], tones: [0, 4, 9] },
  V: { root: 7, pad: [11, 14, 16, 21], scale: [2, 4, 7, 9, 11], tones: [7, 11, 2] },
  home: { root: 0, pad: [7, 14, 16, 21], scale: [0, 2, 4, 7, 9], tones: [0, 4, 7] },
};
// The dominant is kept back for the approach to a big moment.
const PATHS = [['I', 'vi', 'IV', 'vi', 'I', 'IV'], ['I', 'IV', 'vi', 'IV', 'I', 'vi'], ['I', 'vi', 'I', 'IV', 'vi', 'IV']];
const KEYS = [50, 51, 48, 53, 49]; // D, E flat, C, F, D flat
const PACE = 0.75; // scene seconds per real second, as in main.js

// Loudness of each kind of moment, in dB against an ordinary one.
const TIER = { plain: 0, fail: -1.5, small: 4.2, reward: 6.6, big: 7.2, finale: 9 };
const UNIT = 0.04;

// Reward melodies as scale steps away from the note they come to rest on, with spacing in real seconds.
const SHAPES = [
  { run: [-4, -3, -2, 0], gap: 0.08 }, // climb
  { run: [3, 2, 1, 0], gap: 0.13 }, // settle
  { run: [-5, -2, -3, 0], gap: 0.21, roll: true }, // slowly opening chord
  { run: [-2, 1, 2, 0], gap: 0.12 }, // arch
];
const SMALL = [[-2, 0], [2, 1, 0], [-3, -1, 0], [1, 0]];
// Ordinary groups rarely climb, which keeps that shape for rewards.
const ROLLS = [[0, 1, 2, 3], [3, 2, 1, 0], [0, 2, 1, 3], [2, 0, 1, 3], [1, 3, 2, 0]];

const ladder = (key, ch, lo, hi) => {
  const out = [];
  for (let m = lo; m <= hi; m++) if (ch.scale.includes((m - key + 120) % 12)) out.push(m);
  return out;
};
const fold = (m, lo) => lo + ((((m - lo) % 12) + 12) % 12);
const real = (n) => n.t / PACE + n.dt;
const power = (ns, from) => ns.reduce((s, n) => s + n.g * n.g * energy(n, 1, real(n) - from), 0);
const target = (db) => UNIT * 10 ** (db / 10);
const RANK = { fail: 0, small: 1, payoff: 2, connect: 2, big: 3 };

// Voice the chord so each note moves as little as possible from the chord before, without drifting out of range.
function voicing(key, ch, prev) {
  const pcs = [...new Set(ch.pad.map((s) => (key + s) % 12))].sort((a, b) => a - b);
  let best, cost = Infinity;
  for (let r = 0; r < pcs.length; r++) {
    for (const lo of [50, 53, 56, 59]) {
      const v = [];
      for (let i = 0; i < pcs.length; i++) v.push(fold(pcs[(r + i) % pcs.length], i ? v[i - 1] + 2 : lo));
      if (v[v.length - 1] > 76 && best) continue;
      const off = Math.abs(mean(v, (m) => m) - 61);
      const c = prev ? v.reduce((s, m) => s + Math.min(...prev.map((p) => Math.abs(p - m))), 0) + off * 1.5 : off;
      if (c < cost) { cost = c; best = v; }
    }
  }
  return best;
}

/**
 * Returns { notes, chords }. Chords only choose the pitches; nothing is held under the notes. A note starts at scene time t plus dt real seconds.
 * v is the voice, m the MIDI pitch, g loudness, pan -1..1, len a length in scene seconds.
 * d.marks, when present, says which moments pay off or fail (see readMarks).
 */
export function compose(d) {
  const beats = listen(d);
  const seed = d.states.length + d.segments.length;
  const key = KEYS[seed % KEYS.length], path = PATHS[seed % PATHS.length];
  // A merged scene carries its marks already placed in time: [kind, t, whether a step moves there].
  const given = d.cues ? d.cues.map(([kind, t, beat]) => ({ kind, t, b: beat ? beats.find((b) => Math.abs(b.t - t) < 0.02) : undefined }))
    : d.marks ? readMarks(d, d.marks, beats).marks : null;
  const fin = given?.find((m) => m.kind === 'finale') || climax(d, beats);
  const land = (b) => b.t + Math.min(0.15, b.span * 0.25);
  const finAt = fin.b ? land(fin.b) : fin.t + 0.3;

  // When a marked moment sounds: as a reveal appears, as a movement arrives, or just after a still caption.
  const cues = [];
  for (const m of given || guess(d, beats, finAt)) {
    if (m.kind === 'finale' || (m.t > fin.t - 1.5 && m.t < fin.t + 4)) continue;
    const live = !m.b ? [{ box: { x: 0, y: 0 } }] : liveOf(m.b).length ? liveOf(m.b) : m.b.evs;
    const travel = live.filter((e) => e.kind === 'move' || e.kind === 'draw');
    const arrive = travel.length > live.length / 2 && m.b.span >= 0.6;
    const t = !m.b ? m.t + 0.3 : arrive ? m.b.t + Math.min(m.b.span * 0.7, 1.2) : land(m.b);
    const prev = cues[cues.length - 1];
    if (prev && t - prev.t < 1.2) { if (RANK[prev.kind] < RANK[m.kind]) cues.pop(); else continue; }
    cues.push({ ...m, t, live });
  }
  const cueOf = new Map(cues.filter((c) => c.b).map((c) => [c.b, c]));
  const prizes = cues.filter((c) => c.kind !== 'fail');
  const full = prizes.filter((c) => c.kind !== 'small');
  // Keep the space around each payoff clear so it stands out.
  const crowded = (t) => prizes.some((p) => t > p.t - 0.45 && t < p.t + (p.kind === 'small' ? 0.5 : 0.7)) || (t > finAt - 0.6 && t < finAt + 1.5);

  // Harmony is planned around the rewards. Big ones and the finale are approached on the dominant and
  // resolve home; other rewards move the chord on as they land.
  const chords = [];
  let step = 0, prev;
  const setChord = (t, name) => {
    const ch = CHORDS[name];
    prev = voicing(key, ch, prev);
    chords.push({ t, name, ch, bass: fold(key + ch.root, 40), pad: prev });
  };
  const now = () => chords[chords.length - 1];
  const moveOn = (t) => {
    do step++; while (path[step % path.length] === now().name);
    setChord(t, path[step % path.length]);
  };
  setChord(0, 'I');
  const turns = (d.chapters || []).map((c) => c.time);
  const chapterOf = (t) => turns.findLastIndex((c) => c <= t + 0.05);
  // Without a big mark, the last full reward with room around it takes that role.
  const roomy = full.filter((c, i) => c.t < finAt - 6 && c.t - (full[i - 1]?.t ?? 0) > 5);
  const bigs = full.some((c) => c.kind === 'big') ? full.filter((c) => c.kind === 'big') : roomy.slice(-1);
  const goals = [...bigs.map((c) => ({ t: c.t, to: 'I', c })), { t: finAt, to: 'home' }].sort((p, q) => p.t - q.t);
  const plan = [];
  goals.forEach((g, i) => {
    const before = Math.max(0, ...full.filter((c) => c.t < g.t - 0.1).map((c) => c.t + Math.min(1.8, (g.t - c.t) / 2)));
    const pre = beats.find((b) => b.t >= before && b.t < g.t - 2.2 && b.t > g.t - 5.5);
    const turn = Math.max(before, pre ? pre.t : g.t - 3.5);
    if (g.t - turn >= 0.5) plan.push({ t: turn, to: g.c && i % 2 ? 'IV' : 'V' });
    plan.push(g);
    if (g.c) g.c.resolves = true;
  });
  for (const c of full) if (!c.resolves) plan.push({ t: c.t, c });
  for (const b of beats) plan.push({ t: b.t, drift: true });
  plan.sort((p, q) => p.t - q.t || (p.drift ? 1 : 0) - (q.drift ? 1 : 0));
  plan.forEach((p, i) => {
    const since = p.t - now().t;
    if (p.to) {
      const to = p.to === 'IV' && now().name === 'IV' ? 'V' : p.to;
      setChord(p.t, to); return;
    }
    const next = plan.slice(i + 1).find((q) => !q.drift);
    const held = now().name === 'V' || (next?.c?.resolves && now().name === 'IV');
    if (held) return;
    if (p.c) {
      if (p.t > d.duration - 14 && p.t > finAt) { if (now().name !== 'home') setChord(p.t, 'home'); }
      else if (since > 2.5) moveOn(p.t);
      return;
    }
    if (p.t > finAt && (d.duration - finAt < 20 || p.t > d.duration - 14)) {
      if (p.t > d.duration - 14 && now().name !== 'home' && since > 4) setChord(p.t, 'home');
      return;
    }
    if (next && next.t - p.t < 3) return;
    const chapter = turns.some((m) => m > now().t + 0.1 && m <= p.t + 0.05);
    if ((chapter && since > 5) || since > 11) moveOn(p.t);
  });
  const chordAt = (t) => chords.findLast((c) => c.t <= t + 0.01) || chords[0];
  // Notes that would ring into a chord they clash with are left out.
  const scaleAt = (t) => {
    const c = chordAt(t), nx = chords[chords.indexOf(c) + 1];
    if (!nx || nx.t - t > 1.2) return c.ch;
    const scale = c.ch.scale.filter((s) => nx.ch.scale.includes(s));
    return scale.length >= 3 ? { scale } : c.ch;
  };

  // Map position to pitch over the range this scene really uses.
  const all = beats.flatMap(liveOf);
  const span = (f) => {
    const xs = all.map(f).sort((a, b) => a - b);
    const lo = xs[Math.floor(xs.length * 0.05)] ?? -1, hi = xs[Math.floor(xs.length * 0.95)] ?? 1;
    const mid = (lo + hi) / 2, w = Math.max(hi - lo, 2);
    return { w: hi - lo, at: (v) => clamp((v - mid) / w + 0.5) };
  };
  const X = span((e) => e.box.x), Y = span((e) => e.box.y);
  const lean = Y.w < 1.5 ? 0.75 : 0.3;
  const height = (p) => (1 - lean) * Y.at(p.y) + lean * X.at(p.x);

  // Notes are written in gestures. Each gesture is then leveled to its tier as a whole.
  const groups = [];
  let cur;
  const gesture = (db, kind = 'plain') => { cur = { db, kind, ns: [] }; groups.push(cur); };
  const add = (t, v, m, g, x = 0, more) => cur.ns.push({ t: Math.max(0, t), dt: 0, v, m, g, pan: clamp(x / 7, -1, 1) * 0.6, ...more });

  let last = 72, lastAt = -9, dir = 1;
  const heard = [];
  const at = (L, i) => L[clamp(i, 0, L.length - 1)];
  // Choose the scale step nearest the target, pulled toward the previous note and away from recent ones.
  const pick = (t, h, lift = 0, room = 2) => {
    const L = ladder(key, scaleAt(t), 62, 91);
    let want = 66 + h * 19 + lift;
    if (t - lastAt < 2.5) want = last + clamp((want - last) * 0.7, -7, 7);
    let i = -1, cost = Infinity;
    for (let j = 1; j < L.length - room; j++) {
      const ago = heard.lastIndexOf(L[j]);
      const c = Math.abs(L[j] - want) + (ago < 0 ? 0 : 9 - (heard.length - ago) * 1.5) + (Math.sign(L[j] - last) === dir ? 0 : 0.8);
      if (c < cost) { cost = c; i = j; }
    }
    if (L[i] !== last) dir = Math.sign(L[i] - last);
    last = L[i]; lastAt = t;
    heard.push(L[i]); if (heard.length > 4) heard.shift();
    return { L, i };
  };
  const high = (m) => (m + 12 > 96 ? m : m + 12);
  // A consonant partner a third to a fifth above.
  const above = (L, i, gapMin = 3) => { let j = i + 1; while (j < L.length - 1 && L[j] - L[i] < gapMin) j++; return j; };

  // The chord tone nearest `want`, as a step of a wide ladder.
  let rested = 0;
  const rest = (t, want) => {
    const { ch } = chordAt(t), L = ladder(key, ch, 55, 100);
    let i = -1, cost = Infinity;
    L.forEach((m, j) => {
      if (!ch.tones.includes((m - key + 120) % 12) || j < 5 || j > L.length - 5) return;
      const c = Math.abs(m - want) + (m === rested ? 4 : 0);
      if (c < cost) { cost = c; i = j; }
    });
    rested = last = L[i]; lastAt = t;
    return { L, i };
  };
  // A soft gathering of breath that ends where the reward lands, on a note both chords share.
  const buildUp = (t, len, g, least = 0) => {
    const k = prizes.findLast((p) => p.t < t - 0.1);
    len = Math.min(len, t - 0.1, k ? Math.max(least, t - k.t - 0.6) : 9);
    if (len < 0.5) return;
    const was = chordAt(t - len).ch, is = chordAt(t).ch;
    const s = [7, 2, 9, 0, 4].find((s) => was.scale.includes(s) && is.scale.includes(s) && is.tones.includes(s)) ?? 7;
    const m = fold(key + s, 55);
    gesture(0, 'air');
    add(t - len, 'rise', m, g, -1, { len });
  };

  let streak = 0, wonIn = -2, wonAt = -99, shape = seed % SHAPES.length, used = -1, nth = 0, minor = seed % SMALL.length;
  const reward = ({ kind, t, live, resolves }) => {
    // Rewards in one chapter, or close together, form a run that climbs.
    const ch = chapterOf(t);
    streak = ch === wonIn || t - wonAt < 8 ? Math.min(streak + 1, 4) : 0;
    wonIn = ch; wonAt = t;
    const c = chordAt(t), x = mean(live, (e) => e.box.x), h = mean(live, (e) => height(e.box));
    const want = 70 + h * 4 + streak * 2.5;

    if (kind === 'small') {
      const { L, i } = rest(t, want), run = SMALL[minor++ % SMALL.length];
      gesture(TIER.small, 'reward');
      run.forEach((s, n) => add(t, 'keys', at(L, i + s), 0.85 + n * 0.1, x + (n - 0.5) * 1.5, { dt: n * 0.12 }));
      add(t, 'bell', high(L[i]), 0.4, x + 2, { dt: run.length * 0.12 });
      return;
    }
    const big = kind === 'big';
    buildUp(t, big ? 1.05 : 0.6 + ((nth * 0.17) % 0.35), big ? 0.6 : 0.45);
    gesture(big ? TIER.big : TIER.reward + streak * 0.1 - 0.1, 'reward');
    const vary = [1, 1.12, 0.92, 1.05][(nth++ + seed) % 4];
    add(t, 'bass', c.bass, big ? 0.75 : 0.6, 0, { long: big });
    if (kind === 'connect') {
      // Two voices lock into one interval.
      const { L, i } = rest(t, want - 3), j = above(L, i, 5);
      add(t, 'knock', L[i] - 12, 0.7, x);
      add(t, 'keys', L[i], 1, x - 1.5, { long: true });
      add(t, 'keys', at(L, j), 0.8, x + 1.5, { dt: 0.05 * vary, long: true });
      add(t, 'bell', high(L[i]), 0.5, x, { dt: 0.1 });
      add(t, 'bell', high(at(L, j)), 0.36, x + 2, { dt: 0.22 * vary });
    } else {
      // Shapes take turns. A resolving reward comes home by climbing or settling.
      let k = shape % SHAPES.length;
      if (resolves) k = used === 0 ? 1 : used === 1 ? 0 : k % 2;
      shape = (used = k) + (resolves ? 2 : 1);
      const S = SHAPES[k];
      const { L, i } = rest(t, want - mean(S.run, (s) => s) * 1.5);
      const gap = S.gap * vary, stop = (S.run.length - 1) * gap;
      S.run.forEach((s, n) => {
        const home = n === S.run.length - 1;
        add(t, 'keys', at(L, i + s), home ? 1.05 : 0.75 + n * 0.05, x + (n - 1.5) * 1.2, { dt: n * gap, long: home || !!S.roll });
      });
      add(t, 'bell', high(L[i]), 0.45, x + 1, { dt: stop + 0.03 });
      add(t, 'bell', high(at(L, above(L, i, 3))), 0.28, x - 2, { dt: stop + 0.16 });
      if (!S.roll) add(t, 'bell', high(at(L, above(L, i, 7))), 0.2, x + 2.5, { dt: stop + 0.3 });
      c.pad.forEach((m, n) => add(t, 'keys', m, 0.28, (n - 1.5) * 2, { dt: stop + n * 0.03, long: big }));
      if (big) {
        add(t, 'knock', fold(key, 48), 0.5, 0);
        add(t, 'keys', L[i] - 12, 0.6, x - 2, { dt: stop, long: true });
        [above(L, i, 3), above(L, i, 7)].forEach((j, n) => add(t, 'bell', high(at(L, j)), 0.3, n ? 3 : -3, { dt: stop + 0.45 + n * 0.2, long: true }));
        add(t, 'bell', high(L[i]), 0.3, 0, { dt: stop + 0.9 });
      }
    }
  };

  let free = -9, hushAt = -9, failAt = -9, roll = seed;
  const recent = [];
  const load = (t) => recent.filter((r) => t - r < 1.5 && r <= t).length;
  // How many extra notes a gesture may add before a quick run of steps turns into a flurry.
  const spare = (t) => {
    const run = groups.slice(-20).filter((g) => g.kind === 'plain' && g !== cur && t - g.ns[0].t < 3.75);
    return run.length < 3 ? 9 : 14 - run.reduce((n, g) => n + g.ns.filter((x) => energy(x) > 0).length, 0);
  };

  const sigh = (cue) => {
    if (cue.t - failAt < 1.2 || crowded(cue.t)) return;
    // A gentle downward sigh, still inside the chord.
    const x = mean(cue.live, (e) => e.box.x), { L, i } = pick(cue.t, cue.t - failAt < 6 ? 0.45 : 0.15);
    failAt = cue.t;
    gesture(TIER.fail, 'fail');
    add(cue.t, 'keys', at(L, i + 1), 0.8, x);
    add(cue.t, 'keys', at(L, i), 0.9, x, { dt: 0.18 });
    add(cue.t, 'keys', at(L, i) - 12, 0.5, x, { dt: 0.18 });
    free = cue.t + 0.4;
  };
  const sound = (cue) => {
    if (cue.kind === 'fail') return sigh(cue);
    reward(cue); free = cue.t + 0.6;
  };
  const still = cues.filter((c) => !c.b);

  for (const b of beats) {
    while (still.length && still[0].t <= b.t) sound(still.shift());
    const cue = cueOf.get(b);
    const calm = b.t > finAt ? -1 : 0;
    if (cue) { sound(cue); continue; }
    if (b === fin.b) continue;

    const live = liveOf(b).sort((p, q) => p.t - q.t);
    const gone = b.evs.find((e) => e.kind === 'vanish' && e.n > 3);
    if (gone && !live.length && gone.t - hushAt > 2) {
      hushAt = gone.t;
      gesture(0, 'air');
      add(gone.t0, 'air', chordAt(gone.t).pad[0] + 12, 0.5, gone.box.x, { len: clamp(gone.span, 0.5, 1.2) });
    }
    if (!live.length) continue;
    if (live[0].kind === 'flow') { glide(live[0], calm); continue; }

    // Group what starts together and play only a few well-chosen notes of it.
    let voiced = false;
    for (let n = 0; n < live.length;) {
      let m = n + 1;
      while (m < live.length && live[m].t - live[n].t < 0.07) m++;
      const grp = live.slice(n, m);
      n = m;
      const e = grp.reduce((p, q) => (weightOf(q) > weightOf(p) ? q : p));
      const t = Math.min(e.t, b.t + b.span);
      if (crowded(t) || t < free) {
        // A step that would go unheard gets one soft note as it starts.
        if (voiced || live.some((o) => !crowded(o.t) && o.t >= free) || crowded(b.t) || b.t < free) continue;
        voiced = true;
        gesture(TIER.plain - 1 + calm);
        const { L, i } = pick(b.t, height(e.box));
        add(b.t, 'keys', L[i], 1, e.box.x);
        continue;
      }
      const busy = load(t);
      if (busy > (voiced ? 6 : 10)) continue;
      voiced = true;
      gesture(TIER.plain + calm + clamp((weightOf(e) - 0.8) * 1.5, -0.6, 0.6));
      const voice = e.text ? 'glass' : e.b?.kind === 'line' ? 'keys' : 'mallet';
      const lift = e.box.size > 2.5 ? -4 : e.box.size < 0.25 ? 2 : 0;

      if ((e.kind === 'move' || e.kind === 'draw' || e.kind === 'morph') && e.span >= 0.45 && grp.length <= 6 && !crowded(e.t0)) {
        const from = e.kind === 'draw' ? e.b.ends[0] : e.a, to = e.kind === 'draw' ? e.b.ends[1] : e.b;
        const len = Math.max(0.3, t - e.t0);
        const { L, i } = pick(t, height(to), lift);
        const rise = e.kind === 'morph' ? (e.up ? 1 : -1) : Math.sign(height(to) - height(from)) || 1;
        const hops = clamp(Math.min(Math.round(len * 3), spare(e.t0)), 1, 3);
        for (let s = 0; s < hops; s++) {
          const u = s / hops;
          // Upward moves weave instead of climbing straight.
          const off = rise > 0 ? [-1, 1, -2][(hops - 1 - s) % 3] : hops - s;
          add(e.t0 + u * len, 'glass', at(L, i + off), 0.45 + 0.2 * u, from.x + (to.x - from.x) * u);
        }
        add(t, voice, at(L, i), 1, to.x);
        recent.push(e.t0, t);
        free = t + 0.12;
        continue;
      }
      recent.push(t);
      if (grp.length === 1) {
        const { L, i } = pick(t, height(e.box), lift);
        add(t, voice, L[i], 1, e.box.x);
        if (busy < 3 && spare(t) > 1) add(t, e.text ? 'glass' : 'keys', at(L, above(L, i, 4)), 0.45, e.box.x + 1, { dt: 0.11 });
        free = t + 0.14 + busy * 0.02;
        continue;
      }
      // Many at once: a rolled chord that follows their layout.
      const sorted = grp.slice().sort((p, q) => height(p.box) - height(q.box));
      const count = clamp(Math.min(Math.round(1.5 + Math.log2(grp.length)), spare(t)), 1, busy > 3 ? 2 : 4);
      const { L, i } = pick(t, height(sorted[0].box), lift, 5);
      const gapT = clamp((b.span * 0.8) / count, 0.05, 0.1);
      const order = count < 3 ? [0, 2] : ROLLS[roll++ % ROLLS.length];
      for (let s = 0; s < count; s++) {
        const o = sorted[Math.round((order[s] / 3) * (sorted.length - 1))];
        add(t, o.text ? 'glass' : voice, at(L, i + order[s] + (order[s] > 1 ? 1 : 0)), 1 - s * 0.12, o.box.x, { dt: s * gapT });
      }
      if (busy < 3 && spare(t) > 0) add(t, 'keys', high(at(L, i + 1)), 0.35, e.box.x, { dt: count * gapT });
      free = t + 0.18 + count * 0.06;
    }
  }
  still.forEach(sound);

  function glide(e, calm) {
    const tops = e.path.map((p) => p.top), lo = Math.min(...tops), hi = Math.max(...tops);
    const every = 0.3;
    for (let t = e.t0; t < e.t0 + e.span - 0.05; t += every) {
      if (crowded(t)) continue;
      const p = e.path[Math.min(e.path.length - 1, Math.floor(((t - e.t0) / e.span) * e.path.length))];
      const { L, i } = pick(t, hi - lo > 0.5 ? (p.top - lo) / (hi - lo) : height(p));
      gesture(TIER.plain - 1 + calm);
      add(t, 'mallet', L[i], 1, p.x);
    }
  }

  {
    const t = finAt, r = fold(key, 57);
    buildUp(t, 1.5, 0.8, 1);
    gesture(TIER.finale, 'finale');
    add(t, 'bass', fold(key, 40), 0.7, 0, { long: true });
    [-12, -5, 0, 4, 7, 14, 16].forEach((s, n) => add(t, 'keys', r + s, (n < 2 ? 0.4 : 0.55) - n * 0.02, (n - 3) * 1.4, { dt: n * 0.11, long: true }));
    [19, 24, 26, 28, 31, 36].forEach((s, n) => add(t, 'bell', r + s, 0.42 - n * 0.04, n % 2 ? 3 : -3, { dt: 0.45 + n * 0.12 }));
    add(t, 'bell', r + 24, 0.4, 0, { dt: 1.4 });
    add(t, 'keys', r + 12, 0.45, 0, { dt: 1.4, long: true });
  }
  // Close a long tail with one soft echo of the home chord, on the last thing that appears.
  const close = beats.findLast((b) => b.t > finAt + 5 && liveOf(b).length);
  if (close && !cueOf.has(close) && !crowded(land(close))) {
    for (const g of groups) if (g.kind === 'plain' && g.ns[0].t >= close.t - 0.05 && g.ns[0].t < close.t + close.span) g.ns = [];
    const t = land(close), r = fold(key, 50);
    gesture(TIER.plain);
    [12, 19, 24, 28].forEach((s, n) => add(t, 'keys', r + s, 0.5, (n - 1.5) * 2, { dt: n * 0.12, long: true }));
  }

  // A sentence with nothing moving under it gets a few quiet notes.
  for (const l of steps(d, beats)) {
    const t = l.time + 0.3;
    if (l.beats.some((b) => b.t < l.time + 2.5) || crowded(t) || groups.some((g) => g.kind !== 'air' && g.ns.some((n) => Math.abs(n.t - t) < 1.5))) continue;
    const { L, i } = pick(t, 0.4, 0, 4);
    gesture(TIER.plain - 1.5);
    add(t, 'keys', L[i], 1, -1);
    add(t, 'keys', at(L, above(L, i, 5)), 0.6, 1, { dt: 0.2 });
    if (!crowded(t + 0.6)) add(t, 'glass', at(L, i + 1), 0.6, 0, { dt: 0.6 });
  }

  const played = groups.filter((g) => g.ns.length);
  level(played);
  const notes = played.flatMap((g) => g.ns).sort((p, q) => p.t - q.t);
  return { notes, chords, duration: d.duration, finale: finAt, cues: cues.map(({ kind, t }) => ({ kind, t })) };
}

// Loudest one-second stretch of some notes, starting at one of them.
function peak(ns, within = ns) {
  let best = 0;
  for (const s of new Set(ns.filter((n) => energy(n) > 0).map(real))) best = Math.max(best, power(within, s));
  return best;
}

function level(groups) {
  const scale = (g, k) => { for (const n of g.ns) if (energy(n) > 0) n.g *= k; };
  for (const g of groups) { const p = peak(g.ns); if (p > 0) scale(g, Math.sqrt(target(g.db) / p)); }
  // Overlapping ordinary gestures share one budget, so a busy passage never sounds like a payoff.
  const soft = groups.filter((g) => g.kind === 'plain' || g.kind === 'fail').sort((p, q) => real(p.ns[0]) - real(q.ns[0]));
  const cap = target(TIER.plain + 1);
  let done = [];
  for (const g of soft) {
    const t0 = Math.min(...g.ns.map(real));
    done = done.filter((n) => real(n) > t0 - 3);
    const mix = [...done, ...g.ns];
    const starts = mix.filter((n) => real(n) > t0 - 1);
    const over = peak(starts, mix);
    if (over > cap) {
      const own = peak(g.ns), rest = Math.max(0, over - own);
      scale(g, Math.sqrt(clamp((cap - rest) / own, g.kind === 'fail' ? 0.5 : 0.25, 1)));
    }
    done.push(...g.ns);
  }
  // A reward shares its second with whatever still rings around it.
  const around = soft.flatMap((g) => g.ns);
  for (const g of groups) {
    if (g.kind !== 'reward') continue;
    const t0 = real(g.ns[0]);
    const near = around.filter((n) => Math.abs(real(n) - t0) < 2);
    if (!near.length) continue;
    const own = peak(g.ns), extra = peak(g.ns, [...g.ns, ...near]) - own;
    scale(g, Math.sqrt(clamp((own - extra) / own, 0.6, 1)));
  }
}
