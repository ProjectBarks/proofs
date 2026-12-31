// Joins the recorded scenes of a combined entry's sections into one scene, at build time.
import { decode } from '../src/player.js';
import { readMarks } from '../src/score.js';

const FADE = 600, TRIM = 2000; // milliseconds of a fade at a cut, and of the closing wait dropped before one
const SHARED = 'Background';
const EASE = Array.from({ length: 13 }, (_, i) => +((1 - Math.cos((Math.PI * i) / 12)) / 2).toFixed(3));
const secs = (ms) => +(ms / 1000).toFixed(3);

// ---------- Finding repeated background ----------

const STOP = new Set('the and for that this its with from each every any one can has have was were which when then but not here there their they them what how only more than all some into does are you our out two three who whose will would could should must may also been being such these those where why now just over under about after before other same'.split(' '));
const tokens = (s) => s.toLowerCase().replace(/\$[^$]*\$/g, ' § ').match(/[a-z§]+/g) || [];
const words = (t) => new Set(t.filter((w) => w.length > 2 && !STOP.has(w)).map((w) => w.replace(/(ing|ed|es|s|e)$/, '')));
const runs = (t) => new Set(t.slice(2).map((_, i) => t.slice(i, i + 3).join(' ')));
const overlap = (a, b) => [...a].filter((x) => b.has(x)).length / (Math.min(a.size, b.size) || 1);

// Background is the opening run of chapters before the first full reward.
function opening(src) {
  const out = [];
  for (const c of src.chapters.slice(0, Math.min(4, src.chapters.length - 1))) {
    if (c.marks.some((m) => m.kind !== 'small' && m.kind !== 'fail')) break;
    const t = tokens(c.lines.map((l) => l.text).join(' '));
    out.push(Object.assign(c, { words: words(t), runs: runs(t) }));
  }
  return out;
}
// Parallel chapters on different problems share many words, so only a clear repeat is dropped unasked.
function repeats(sources) {
  const seen = [], drop = new Set(), twin = new Map(), maybe = [];
  for (const src of sources) {
    const mine = opening(src);
    for (const c of mine) {
      for (const o of seen) {
        const w = overlap(c.words, o.words), r = overlap(c.runs, o.runs);
        if (r >= 0.6 || (w >= 0.5 && c.title.toLowerCase() === o.title.toLowerCase())) { drop.add(c); twin.set(c, o); break; }
        if (w >= 0.5 || r >= 0.15) maybe.push(`"${name(c)}" may repeat "${name(o)}"`);
      }
    }
    seen.push(...mine.filter((c) => !drop.has(c)));
  }
  return { drop, twin, maybe };
}

// ---------- Reading the choices in the front matter ----------

const name = (c) => `${c.src.id} | ${c.title}`;
function named(list, key, sources, ids, where) {
  if (list === undefined) return [];
  if (!Array.isArray(list)) throw new Error(`${where}: "merge.${key}" must be a list of "<id> | <chapter title>"`);
  return list.flatMap((x) => {
    const [id, title] = String(x).split(/\s*\|\s*/);
    if (!ids.includes(id) || !title) throw new Error(`${where}: write each "merge.${key}" entry as "<id> | <chapter title>", with an id from "combines"`);
    const src = sources.find((s) => s.id === id);
    if (!src) return []; // its section has left the group
    const c = src.chapters.find((c) => c.title === title);
    if (!c) throw new Error(`${where}: ${id} has no chapter "${title}". It has: ${src.chapters.map((c) => c.title).join(', ')}`);
    return [c];
  });
}

// ---------- Copying recorded data ----------

function table(out) {
  const seen = new Map();
  return (row) => {
    const k = JSON.stringify(row);
    if (!seen.has(k)) seen.set(k, out.push(row) - 1);
    return seen.get(k);
  };
}
const memo = (f) => { const m = new Map(); return (i) => (m.has(i) ? m.get(i) : m.set(i, f(i)).get(i)); };

function copier(d, out, put) {
  const shape = memo((i) => put.shapes(d.shapes[i])), color = memo((i) => put.colors(d.colors[i])), curve = memo((i) => put.curves(d.curves[i]));
  const state = memo((i) => { const [s, x, y, w, h, f, k, ...rest] = d.states[i]; return out.states.push([shape(s), x, y, w, h, color(f), color(k), ...rest]) - 1; });
  const item = memo((i) => out.items.push(d.items[i].map(([a, b, t0, t1, ...cv]) => [state(a), state(b), t0, t1, ...cv.map(curve)])) - 1);
  return memo((i) => out.lists.push(d.lists[i].map((id) => (id >= 0 ? state(id) : -1 - item(-1 - id)))) - 1);
}

// ---------- Merging ----------

function source({ id, label, n, raw, marks, html, caption }, where) {
  const { marks: found } = readMarks(decode(raw), marks);
  const src = { id, label, n, raw, caption, marked: Boolean(marks) };
  const list = raw.chapters?.length ? raw.chapters : [{ title: label, time: 0 }];
  // Chapter times are rounded to hundredths, so each cut snaps to its segment.
  const cut = (t) => (raw.segments.find((s) => Math.abs(s[0] - t * 1000) <= 10)?.[0] ?? Math.round(t * 1000));
  const starts = list.map((c, i) => (i ? cut(c.time) : 0)), end = Math.round(raw.duration * 1000);
  src.chapters = list.map((c, i) => {
    const from = starts[i], to = starts[i + 1] ?? end, last = i === list.length - 1;
    const inside = (t) => (i === 0 || t * 1000 >= from - 50) && (last || t * 1000 < to - 50);
    const all = (raw.lines || []).map((l, k) => ({ ...l, html: html[k].html })), lines = all.filter((l) => inside(l.time));
    const held = i && !(lines[0] && lines[0].time * 1000 - from < 50) && all.findLast((l) => l.time * 1000 < from);
    return {
      src, i, title: c.title, from, to, last, held: held && { ...held, time: from / 1000 }, lines,
      segments: raw.segments.filter(([s]) => s >= from && s < to),
      marks: found.filter((m) => inside(m.t)),
    };
  });
  if (!raw.segments.length) throw new Error(`${where}: the scene of ${id} is empty`);
  return src;
}

/**
 * parts: [{ id, label, n, raw, marks, html, caption }] in section order. top: the id whose poster is shown.
 * plan: the "merge" front matter, { shared: [...], skip: [...] }. Without it, clear repeats are dropped.
 */
export function merge(parts, { top, plan, ids, where }) {
  const sources = parts.map((p) => source(p, where));
  const { unit, grid } = sources[0].raw;
  if (sources.some((s) => s.raw.unit !== unit || s.raw.grid !== grid)) throw new Error(`${where}: these scenes were recorded differently. Run: npm run render`);
  let shared = [], drop, maybe = [], twin = new Map();
  if (plan !== undefined) {
    if (!plan || typeof plan !== 'object' || Object.keys(plan).some((k) => k !== 'shared' && k !== 'skip')) throw new Error(`${where}: "merge" takes "shared" and "skip"`);
    shared = named(plan.shared, 'shared', sources, ids, where);
    drop = new Set(named(plan.skip, 'skip', sources, ids, where));
    const both = shared.find((c, i) => drop.has(c) || shared.indexOf(c) !== i);
    if (both) throw new Error(`${where}: "merge" names "${name(both)}" twice`);
  } else ({ drop, twin, maybe } = repeats(sources));

  const groups = [{ label: SHARED, n: 0, chapters: shared }, ...sources.map((s) => ({ label: s.label, n: s.n, chapters: s.chapters.filter((c) => !drop.has(c) && !shared.includes(c)) }))];
  const empty = groups.slice(1).find((g) => !g.chapters.length);
  if (empty) throw new Error(`${where}: "merge" leaves no chapters in section ${empty.n}`);
  const order = groups.flatMap((g) => g.chapters.map((c) => ({ ...c, g })));

  const out = { shapes: [], colors: [], states: [], curves: [], items: [], lists: [], segments: [], unit, grid, chapters: [], lines: [] };
  const put = { shapes: table(out.shapes), colors: table(out.colors), curves: table(out.curves) };
  for (const s of sources) s.copy = copier(s.raw, out, put);
  const seen = (i) => { const s = out.states[i]; return out.colors[s[5]][3] > 1 || (s[7] > 0.01 && out.colors[s[6]][3] > 1); };
  const ghost = memo((i) => { const s = [...out.states[i]]; for (const k of [5, 6]) s[k] = put.colors([...out.colors[s[k]].slice(0, 3), 0]); return out.states.push(s) - 1; });
  // What a list shows as it starts or ends.
  const frame = (l, end) => out.lists[l].flatMap((id) => {
    if (id >= 0) return [id];
    const tw = end ? out.items[-1 - id].at(-1) : out.items[-1 - id][0], k = end ? -1 : 0;
    return tw[6] !== undefined && out.curves[tw[6]].at(k) - out.curves[tw[5]].at(k) < 0.5 ? [] : [tw[end ? 1 : 0]];
  }).filter(seen);
  let t = 0;
  const fade = (states, into) => {
    if (!states.length) return;
    const cv = put.curves(EASE);
    const l = states.map((s) => -out.items.push([[into ? ghost(s) : s, into ? s : ghost(s), 0, FADE, cv]]));
    out.segments.push([t, FADE, out.lists.push(l) - 1]);
    t += FADE;
  };
  const joined = (a, b) => a && b && a.src === b.src && b.i === a.i + 1;

  const lines = [], marks = [], spans = [], placed = new Map();
  let poster;
  order.forEach((c, k) => {
    const prev = order[k - 1], next = order[k + 1];
    const segs = c.segments.map(([s, d, l]) => [s - c.from, d, c.src.copy(l)]);
    if (!spans.length || spans.at(-1).g !== c.g) spans.push({ g: c.g, label: c.g.label, n: c.g.n, time: secs(t) });
    out.chapters.push({ title: c.title, time: secs(t) });
    const start = t;
    if (prev && !joined(prev, c) && segs.length) fade(frame(segs[0][2], false), true);
    const shift = (s) => secs(Math.max(start, t + Math.round(s * 1000) - c.from));
    (c.held && !joined(prev, c) ? [c.held, ...c.lines] : c.lines).forEach((l, i) => {
      const time = i === 0 && !joined(prev, c) && l.time * 1000 - c.from < 50 ? secs(start) : shift(l.time);
      out.lines.push({ text: l.text, time });
      lines.push({ time, html: l.html });
    });
    for (const m of c.marks) marks.push({ kind: m.kind, t: shift(m.t), beat: m.b ? 1 : 0, g: c.g });
    const p = c.src.raw.poster * 1000;
    if (c.src.id === top && p >= c.from && (p < c.to || c.last)) poster = shift(c.src.raw.poster);
    let len = c.to - c.from;
    const tail = segs.at(-1);
    if (c.last && next && tail && tail[1] >= 3000 && out.lists[tail[2]].every((id) => id >= 0)) { tail[1] -= TRIM; len -= TRIM; }
    for (const [s, d, l] of segs) out.segments.push([t + s, d, l]);
    placed.set(c.src.chapters[c.i], { start, at: t, end: t + len, next: next && joined(c, next) });
    t += len;
    if (next && !joined(c, next) && tail) fade(frame(tail[2], true), false);
  });
  const end = out.segments.at(-1);
  out.segments.push([t, 0, out.lists.push(frame(end[2], true)) - 1]);
  out.poster = poster ?? secs(t);
  out.duration = secs(t);
  out.sections = spans.map(({ label, n, time }) => ({ label, n, time }));

  // One closing chord, for the last section. Earlier finales sound as big rewards.
  if (sources.every((s) => s.marked)) {
    const fin = marks.findLast((m) => m.kind === 'finale' && m.g === order.at(-1).g);
    out.cues = marks.map((m) => [m.kind === 'finale' && m !== fin ? 'big' : m.kind, m.t, m.beat]);
  }
  const captions = sources.filter((s) => s.caption).map((s) => ({ n: s.n, html: s.caption }));
  // Where a stretch of one source's animation plays in the merged one. A stretch that was cut short ends at the cut.
  const move = (id, a, b) => {
    const src = sources.find((s) => s.id === id), from = a * 1000, to = b * 1000;
    if (!src) return null;
    const c = src.chapters.findLast((c) => c.from <= from + 50) || src.chapters[0];
    if (!placed.has(c)) {
      // A chapter left out as a repeat is shown by the one it repeats.
      const said = (o) => words(tokens(o.lines.map((l) => l.text).join(' ')));
      const like = (o) => (o.title.toLowerCase() === c.title.toLowerCase() ? 2 : overlap(said(c), said(o)));
      const o = twin.get(c) || [...placed.keys()].filter((o) => o.src !== src && like(o) >= 0.25).sort((x, y) => like(y) - like(x))[0];
      return o ? [secs(placed.get(o).start), secs(placed.get(o).end)] : null;
    }
    let k = c.i, p = placed.get(c);
    const start = from - c.from < 50 ? p.start : p.at + from - c.from;
    while (p.next && src.chapters[k].to < to - 50) p = placed.get(src.chapters[++k]);
    return [secs(start), secs(Math.min(p.end, p.at + to - src.chapters[k].from))];
  };
  return { scene: out, move, animation: { duration: out.duration, chapters: out.chapters, lines, sections: out.sections, captions }, dropped: [...drop].map(name), maybe };
}
