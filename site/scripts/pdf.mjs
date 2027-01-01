// Typesets each proof with pdflatex. Wide formulas are measured and broken across lines first.
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { clean, dress, foreign, others } from './glyphs.mjs';
import { cells, gather, latex, packages, rows, tokens, walk, whole } from './latex.mjs';

const PLACES = ['/Library/TeX/texbin/pdflatex', '/usr/texbin/pdflatex'];
export const engine = () => [...(process.env.PATH || '').split(path.delimiter).filter(Boolean).map((d) => path.join(d, process.platform === 'win32' ? 'pdflatex.exe' : 'pdflatex')), ...PLACES].find((f) => fs.existsSync(f));

function run(dir, name, src, kit) {
  fs.writeFileSync(path.join(dir, `${name}.tex`), kit ? dress(src, kit, kit.lost) : src);
  return new Promise((ok) => {
    execFile(kit?.engine || engine(), ['-interaction=nonstopmode', '-halt-on-error', '-no-shell-escape', `${name}.tex`],
      { cwd: dir, timeout: 120000, maxBuffer: 1 << 26, env: { ...process.env, max_print_line: '10000', error_line: '254', half_error_line: '238', openout_any: 'p', openin_any: 'p' } },
      (err) => {
        const file = path.join(dir, `${name}.log`);
        const log = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : String(err?.message || '');
        ok({ ok: !err, log });
      });
  });
}
const why = (log) => {
  const i = log.search(/^! /m);
  return (i < 0 ? log.slice(-1500) : log.slice(i)).replace(/\n(?:!  ==> Fatal error|Here is how much)[\s\S]*/, '').replace(/\nSee the LaTeX manual[\s\S]*?\n\s*\n/, '\n').slice(0, 1500);
};

// ---------- Breaking wide formulas ----------

const set = (s) => new Set(s.split(' '));
const REL = set('= < > \\le \\ge \\leq \\geq \\ne \\neq \\approx \\equiv \\sim \\simeq \\cong \\in \\notin \\subset \\subseteq \\supset \\supseteq \\subsetneq \\to \\mapsto \\rightarrow \\Rightarrow \\implies \\iff \\Leftrightarrow \\Longrightarrow \\longrightarrow \\longmapsto \\prec \\succ \\preceq \\succeq \\lesssim \\gtrsim \\asymp \\ll \\gg \\propto \\coloneqq \\triangleq \\leqslant \\geqslant \\leftrightarrow \\vdash \\models');
const BIN = set('+ - \\cdot \\times \\pm \\mp \\cup \\cap \\setminus \\wedge \\vee \\oplus \\otimes \\land \\lor \\sqcup \\ast \\div');
const OPEN = set('( [ \\{ \\langle \\lfloor \\lceil \\lbrace \\lvert \\lVert \\lbrack');
const CLOSE = set(') ] \\} \\rangle \\rfloor \\rceil \\rbrace \\rvert \\rVert \\rbrack');
const SPACE = set('\\quad \\qquad');
const GLUE = set('\\, \\; \\: \\! ~').add('\\ ');

/** Places where a formula may break: {at, from, cost, kind}. The line before ends at `at`; the next starts at `from`. */
function breaks(ts) {
  const out = [];
  let soft = 0, prev = '', skip = false;
  const solid = (j) => { while (j < ts.length && (ts[j] === ' ' || GLUE.has(ts[j]) || SPACE.has(ts[j]))) j++; return j; };
  walk(ts, (t, i, d) => {
    if (d > 0 || t === ' ') return;
    if (skip) { skip = false; return; }
    if (t === '}' || t === '\\right' || t.startsWith('\\end{')) { prev = '}'; skip = t === '\\right'; return; }
    const deep = soft > 0 ? 8 : 0;
    const operand = prev && !REL.has(prev) && !BIN.has(prev) && !OPEN.has(prev) && !/^[,;:&^_]$|^\\(left|not|big\w*|Big\w*|quad|qquad)$/.test(prev);
    if (SPACE.has(t) && prev && !SPACE.has(prev)) {
      const j = solid(i);
      if (j < ts.length) out.push({ at: i, from: j, cost: deep + (t === '\\qquad' ? 0 : 0.5), kind: 'gap' });
    } else if ((t === ',' || t === ';') && !/\d,\d\d\d/.test(ts.slice(i - 1, i + 4).join(''))) {
      const j = solid(i + 1);
      if (j < ts.length && !ts.slice(i + 1, j).some((x) => SPACE.has(x))) out.push({ at: i + 1, from: j, cost: deep + 1, kind: 'gap' });
    } else if (REL.has(t) && operand) {
      out.push({ at: i, from: i, cost: deep + 2, kind: 'rel' });
    } else if (BIN.has(t) && operand) {
      out.push({ at: i, from: i, cost: deep + 4, kind: 'bin' });
    }
    if (OPEN.has(t)) soft++;
    if (CLOSE.has(t)) soft = Math.max(0, soft - 1);
    if (!GLUE.has(t)) prev = t;
  });
  return out.filter((b) => b.at > 0);
}

const join = (ts, a, b) => ts.slice(a, b).join('').trimStart().replace(/(?<!\\)\s+$/, '');
const lead = (b) => (b && b.kind !== 'gap' ? '{}' : '');

/** The cheapest way to break a formula into lines of at most `room` points. Returns [{text, kind}] or null. */
function split(s, room, width, indent = 0) {
  const ts = tokens(s), bs = breaks(ts);
  if (!bs.length) return null;
  const stops = [{ at: 0, from: 0, cost: 0, kind: '' }, ...bs, { at: ts.length, from: ts.length, cost: 0 }];
  const seg = stops.slice(0, -1).map((b, i) => width(lead(b) + join(ts, b.from, stops[i + 1].at)));
  const gap = stops.map((b) => (b.at < b.from ? width(join(ts, b.at, b.from)) : 0));
  if ([...seg, ...gap].some((w) => w === undefined)) return undefined;
  const n = stops.length - 1, best = [{ cost: 0 }];
  for (let j = 1; j <= n; j++) {
    let w = 0;
    for (let i = j - 1; i >= 0; i--) {
      w += seg[i] + (i < j - 1 ? gap[i + 1] : 0);
      const cap = room - (i ? indent : 0);
      if (w > cap && i < j - 1) break;
      if (!best[i]) continue;
      const over = w > cap ? 100 + (w - cap) : 0;
      const slack = (1 - Math.min(1, w / cap)) ** 2 * 4;
      const cost = best[i].cost + 10 + over + slack + stops[i].cost * 4;
      if (!best[j] || cost < best[j].cost) best[j] = { cost, i, over: over > 0 || best[i].over };
    }
  }
  const lines = [];
  for (let j = n; j > 0; j = best[j].i) lines.unshift({ text: join(ts, stops[best[j].i].from, stops[j].at), kind: stops[best[j].i].kind });
  lines.over = best[n].over;
  return lines;
}

const INDENT = 22;

/** Lays one long formula out over several lines. */
function stack(s, room, width) {
  // A chain of relations lines up on its first relation.
  const ts = tokens(s), bs = breaks(ts), first = bs.find((b) => b.kind === 'rel' && b.cost < 8);
  if (first && !bs.some((b) => b.kind === 'gap' && b.cost < 8)) {
    const lhs = join(ts, 0, first.at), lw = width(lhs);
    if (lw === undefined) return undefined;
    if (lw < room * 0.4) {
      const lines = split(join(ts, first.at, ts.length), room - lw - INDENT - 12, width);
      if (lines === undefined) return undefined;
      if (lines && !lines.over) return `\\begin{aligned}${lhs}&${lines.map((l, i) => (i && l.kind === 'bin' ? `\\quad ${l.text}` : l.text)).join('\\\\&')}\\end{aligned}`;
    }
  }
  const lines = split(s, room - 12, width, INDENT);
  if (!lines) return lines;
  if (lines.slice(1).every((l) => l.kind === 'gap')) return gather(lines.map((l) => l.text));
  return `\\begin{aligned}&${lines.map((l, i) => (i ? `\\quad ${l.text}` : l.text)).join('\\\\&')}\\end{aligned}`;
}

function spread(rs, room, width) {
  const out = [];
  let wait = false;
  for (const r of rs) {
    const w = width(r);
    if (w === undefined) { wait = true; continue; }
    if (w <= room - 12) { out.push(r); continue; }
    const lines = split(r, room - 12, width);
    if (lines === undefined) { wait = true; continue; }
    out.push(...(lines ? lines.map((l) => (l.kind === 'gap' || !l.kind ? l.text : `{}${l.text}`)) : [r]));
  }
  return wait ? undefined : gather(out);
}

function realign(body, room, width) {
  let grid = rows(body).map(cells);
  const cols = Math.max(...grid.map((r) => r.length));
  // Side-by-side pairs go one under another.
  if (cols > 2) grid = grid.flatMap((r) => Array.from({ length: Math.ceil(r.length / 2) }, (_, k) => r.slice(2 * k, 2 * k + 2)).filter((p) => p.some(Boolean)));
  grid = grid.map(([a = '', b = '']) => [a, b]);
  const ws = grid.map(([a, b]) => [width(a), width(`{}${b}`)]);
  if (ws.flat().some((w) => w === undefined)) return undefined;
  const left = Math.max(...ws.map((w) => w[0]));
  const flat = () => spread(grid.map(([a, b]) => `${a}${b}`), room, width);
  if (left > room * 0.45) return flat();
  const out = [];
  let wait = false;
  let stuck = false;
  grid.forEach(([a, b], i) => {
    const cap = room - left - 16;
    if (ws[i][1] <= cap) { out.push(`${a}&${b}`); return; }
    const lines = split(b, cap, width, INDENT);
    if (lines === undefined) { wait = true; return; }
    if (!lines || lines.over || lines.some((l) => l.kind === 'gap')) { stuck = true; return; }
    out.push(...lines.map((l, k) => (k ? `&${l.kind === 'rel' ? '' : '\\quad '}${l.text}` : `${a}&${l.text}`)));
  });
  if (wait) return undefined;
  return stuck ? flat() : `\\begin{aligned}${out.join('\\\\')}\\end{aligned}`;
}

/** A version of the formula that fits in `room` points, or undefined while widths are missing. */
function fitted(s, room, width) {
  const w = width(s);
  if (w === undefined) return undefined;
  if (w <= room) return s;
  const e = whole(s);
  let f = null;
  if (!e) f = stack(s, room, width);
  else if (e.name === 'aligned') f = realign(e.body, room, width);
  else if (e.name === 'gathered') f = spread(rows(e.body), room, width);
  if (f === undefined) return undefined;
  if (f) {
    const fw = width(f);
    if (fw === undefined) return undefined;
    if (fw <= room) return f;
    s = fw < w ? f : s;
  }
  return `\\resizebox{${Math.floor(room)}pt}{!}{$\\displaystyle ${s}$}`;
}

// ---------- Running LaTeX ----------

const PRE = (s) => `\\documentclass[11pt]{amsart}\n${packages(s)}\n\\usepackage{color}\n${['blue', 'gold', 'teal', 'red', 'green'].map((c) => `\\definecolor{${c}}{gray}{0}`).join('')}\n\\newsavebox\\gauge\n\\newcommand\\measure[2]{\\sbox\\gauge{$\\displaystyle #2$}\\typeout{GAUGE #1 \\the\\wd\\gauge}}\n\\begin{document}\n\\typeout{GAUGE line \\the\\textwidth}\\typeout{GAUGE indent \\the\\leftmargini}\n`;

async function measure(dir, list, widths, kit) {
  const src = list.map((f, i) => `\\measure{${i}}{${f}}`).join('\n');
  const r = await run(dir, 'gauge', `${PRE(src)}${src}\n\\end{document}\n`, kit);
  if (!r.ok) throw new Error(`LaTeX could not set a formula:\n${why(r.log)}`);
  for (const [, k, v] of r.log.matchAll(/^GAUGE (\w+) (-?[\d.]+)pt/gm)) widths.set(/^\d+$/.test(k) ? list[+k] : `\0${k}`, +v);
}

async function fitter(dir, wanted, kit) {
  const widths = new Map([['', 0], ['{}', 0]]);
  await measure(dir, [...new Set(wanted.map(([f]) => f))], widths, kit);
  // The abstract is set narrower than the text.
  const room = ({ numbered, depth, qed, narrow }) => widths.get('\0line') - (depth + (narrow ? 4 : 0)) * widths.get('\0indent') - (numbered ? 40 : 0) - (qed ? 20 : 0) - 2;
  const done = new Map();
  const key = (f, o) => `${room(o)}\0${f}`;
  for (let round = 0; round < 12; round++) {
    const need = new Set();
    const width = (f) => { const w = widths.get(f); if (w === undefined) need.add(f); return w; };
    for (const [f, o] of wanted) {
      if (done.has(key(f, o))) continue;
      const g = fitted(f, room(o), width);
      if (g !== undefined) done.set(key(f, o), g);
    }
    if (!need.size) break;
    await measure(dir, [...need], widths, kit);
  }
  return (f, o) => done.get(key(f, o)) ?? f;
}

const overfull = (log) => [...log.matchAll(/^Overfull \\hbox \(([\d.]+)pt too wide\) (?:in paragraph at lines (\d+)--(\d+)|in alignment at lines (\d+)--(\d+)|detected at line (\d+))/gm)]
  .map((m) => ({ by: +m[1], from: +(m[2] || m[4] || m[6]), to: +(m[3] || m[5] || m[6]), para: Boolean(m[2]) }));

const missing = (log) => [...log.matchAll(/Missing character: There is no (\S+)/gu)].map((m) => m[1]).filter((c) => /[^\x00-\x7f]/.test(c));

async function typeset(doc, dir, link, lacks) {
  const wanted = [];
  const first = clean(latex(doc, { link, fit: (f, o) => { wanted.push([clean(f), o]); return f; } }));
  const kit = lacks || foreign(first) ? { ...(await others(engine())), lost: new Set(), lacks } : null;
  const fit = await fitter(dir, wanted, kit);
  const loose = new Set();
  let src, r;
  for (let tries = 0; tries < 3; tries++) {
    src = clean(latex(doc, { link, fit: (f, o) => fit(clean(f), o), loose }));
    r = await run(dir, 'doc', src, kit);
    if (!r.ok) throw new Error(`LaTeX failed:\n${why(r.log)}`);
    const lines = src.split('\n');
    const before = loose.size;
    for (const o of overfull(r.log).filter((o) => o.para && o.by > 1)) {
      for (let i = o.from - 1; i >= 0 && i > o.from - 40; i--) {
        const m = lines[i].match(/%p(\d+)$/);
        if (m) { loose.add(+m[1]); break; }
      }
    }
    if (loose.size === before) break;
  }
  for (let i = 0; i < 3 && /Rerun to get|may have changed/.test(r.log); i++) {
    r = await run(dir, 'doc', src, kit);
    if (!r.ok) throw new Error(`LaTeX failed:\n${why(r.log)}`);
  }
  const bad = r.log.match(/^.*(?:Reference .* undefined|Citation .* undefined|multiply defined|multiply-defined).*$/m);
  if (bad) throw new Error(`LaTeX reported: ${bad[0]}`);
  const gone = r.log.match(/^.*Missing character.*$/m);
  if (gone) {
    // A character that this installation's fonts lack is tried once more in another font.
    const cs = missing(r.log);
    if (!lacks && cs.length) return typeset(doc, dir, link, new Set(cs));
    if (!cs.length) throw new Error(`LaTeX reported: ${gone[0]}`);
    console.warn(`warning: ${doc.id}: ${gone[0]}`);
  }
  if (kit?.lost.size) console.warn(`warning: ${doc.id}: no font has ${[...kit.lost].slice(0, 20).join(' ')}; the PDF shows their code points`);
  return overfull(r.log);
}

/** Writes <out>/<id>/<id>.pdf for each {id, doc}. `link` turns the id of a linked proof into its address. */
export async function printAll(docs, out, link) {
  if (!docs.length) return;
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'pdf-'));
  const todo = [...docs];
  const worker = async () => {
    for (let d; (d = todo.shift());) {
      const dir = path.join(tmp, d.id);
      fs.mkdirSync(dir);
      try {
        const over = await typeset(d.doc, dir, link).catch((e) => {
          // The abstract comes from outside the gallery's checks. If only it fails, the PDF goes without it.
          if (!d.doc.front?.abstract) throw e;
          return typeset({ ...d.doc, front: { ...d.doc.front, abstract: '' } }, dir, link).then((o) => { console.warn(`warning: ${d.id}: PDF without its abstract: ${e.message.slice(0, 300)}`); return o; }, () => { throw e; });
        });
        for (const o of over.filter((o) => o.by > 1)) console.warn(`warning: ${d.id}: PDF line ${o.from} is ${o.by}pt too wide`);
        fs.mkdirSync(path.join(out, d.id), { recursive: true });
        fs.copyFileSync(path.join(dir, 'doc.pdf'), path.join(out, d.id, `${d.id}.pdf`));
      } catch (e) {
        todo.length = 0;
        throw new Error(`${d.id}: PDF: ${e.message}`);
      }
    }
  };
  try {
    await Promise.all(Array.from({ length: Math.min(8, os.availableParallelism?.() || 2, docs.length) }, worker));
  } finally {
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}
