// Prints each proof, its title and the proof itself, to a PDF with headless Chrome.
// CHROME_PATH names the browser when it is not found in the usual places.
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { esc } from '../src/markup.js';

// The colors of the dark page, darkened for white paper.
const INK = { '#58C4DD': '#0b6e99', '#F7D96F': '#9a6700', '#5CD0B3': '#0f7b6c', '#FC6255': '#c0392b', '#83C167': '#3d7a1f' };
const MATHML = /<span class="katex-mathml">[\s\S]*?<\/math><\/span>/g;
// US Letter with one-inch sides, in CSS pixels.
const WIDTH = 624, HEIGHT = 880;

const CSS = `
@page { size: letter; margin: 0.9in 1in; @bottom-center { content: counter(page); font: 500 10pt 'CMU Serif', serif; color: #666; } }
* { box-sizing: border-box; }
body { width: ${WIDTH}px; margin: 0; color: #111; background: #fff; font: 500 11.5pt/1.5 'CMU Serif', 'Latin Modern Roman', serif; orphans: 3; widows: 3; overflow-wrap: break-word; }
h1 { margin: 0 0 1.4em; font-size: 21pt; line-height: 1.2; font-weight: 500; text-align: center; text-wrap: balance; }
h2 { margin: 2.2em 0 1em; padding-top: .6em; border-top: 1px solid #999; font-size: 17pt; line-height: 1.25; font-weight: 700; }
h1 + h2 { margin-top: 0; padding-top: 0; border: 0; }
.credit { margin-bottom: 1.6em; padding-bottom: 1em; border-bottom: 1px solid #ccc; }
h1, h2, h3, h4, h5, h6, .lead-in { break-after: avoid; break-inside: avoid; }
h4 { margin: 2em 0 .8em; font-size: 14pt; line-height: 1.3; font-weight: 700; }
h4 > span { margin-right: .7em; }
h4.sub { font-size: 12pt; }
p { margin: 0 0 .6em; text-wrap: pretty; }
a { color: inherit; text-decoration-color: #999; text-underline-offset: 2px; }
b, strong { font-weight: 700; }
ul, ol { margin: .4em 0 .6em; padding-left: 1.5em; }
tr, pre, .eq, .whole { break-inside: avoid; }
pre { white-space: pre-wrap; }
code { font-size: .9em; }
table { margin: .8em auto; border-collapse: collapse; }
th, td { padding: .2em .7em; border-bottom: 1px solid #ccc; }
blockquote { margin: .8em 1.5em; }
.katex { font-size: 1em; }
.katex .mark { font-family: 'CMU Serif', serif; font-weight: 500; }
:is(em, .blk-theorem .stmt, .blk-conjecture .stmt) .mark { font-style: italic; }
:is(h2, h4, b, strong, .blk-title) .mark { font-weight: 700; }
.eq { margin: .7em 0; }
.eq .katex-display { margin: 0; }
.blk { margin: 0 0 1.1em; }
.blk-theorem { margin: 1.3em 0; }
.stage-of { margin-top: 2em; }
h1 + .stage-of, h2 + .stage-of { margin-top: 0; }
.blk p.runin { display: inline; }
.blk p.runin + * { margin-top: .6em; }
.blk-title { font-weight: 700; }
.blk-theorem .stmt, .blk-conjecture .stmt { font-style: italic; }
.blk-theorem .blk-title, .blk-conjecture .blk-title, .blk-conjecture .blk-name { font-style: normal; }
.pf { margin-top: .5em; }
.pf-title { font-style: italic; }
.pf > p:last-child::after { content: ''; display: inline-block; width: .55em; height: .7em; margin-left: .6em; border: 1px solid #555; }
`;

const NAMES = ['google-chrome-stable', 'google-chrome', 'chromium', 'chromium-browser', 'chrome', 'microsoft-edge'];
const PLACES = [
  '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
  '/Applications/Chromium.app/Contents/MacOS/Chromium',
  '/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge',
  '/Applications/Brave Browser.app/Contents/MacOS/Brave Browser',
  ...[process.env.PROGRAMFILES, process.env['PROGRAMFILES(X86)'], process.env.LOCALAPPDATA].filter(Boolean)
    .flatMap((d) => [`${d}\\Google\\Chrome\\Application\\chrome.exe`, `${d}\\Microsoft\\Edge\\Application\\msedge.exe`]),
];
export const browser = () => process.env.CHROME_PATH
  || [...(process.env.PATH || '').split(path.delimiter).flatMap((d) => NAMES.map((n) => path.join(d, n))), ...PLACES].find((f) => fs.existsSync(f));

const sheet = (dir, file) => {
  const base = pathToFileURL(fs.realpathSync(path.resolve('node_modules', dir))).href;
  return fs.readFileSync(path.resolve('node_modules', dir, file), 'utf8').replace(/url\((?:\.\/)?(f(?:onts|iles)\/[^)]+)\)/g, `url(${base}/$1)`);
};

// Runs in the page before printing: waits for fonts, fits wide formulas and keeps short statements whole.
async function fit(height) {
  await Promise.all([...document.fonts].map((f) => f.load().catch(() => {})));
  await document.fonts.ready;
  for (const eq of document.querySelectorAll('.eq')) {
    const k = eq.querySelector('.katex'), room = eq.clientWidth;
    k.style.display = 'inline-block';
    const tag = k.querySelector('.katex-tag');
    const need = k.getBoundingClientRect().width + (tag ? 2 * tag.getBoundingClientRect().width + 16 : 0);
    k.style.display = '';
    if (need > room) eq.style.fontSize = `${Math.floor((room / need) * 99) / 100}em`;
  }
  for (const k of document.querySelectorAll('.katex')) {
    if (k.closest('.eq')) continue;
    // Punctuation right after a formula stays on the line of its last piece.
    const next = k.nextSibling, mark = next?.nodeType === 3 && next.data.match(/^[,.;:!?)\]’”]+/)?.[0];
    const last = k.querySelector('.katex-html > .katex-base:last-child');
    if (mark && last) {
      const m = document.createElement('span');
      m.className = 'mark';
      m.textContent = mark;
      last.append(m);
      next.deleteData(0, mark.length);
    }
    const room = k.closest('td, th, li')?.clientWidth || document.body.clientWidth;
    const need = Math.max(...[...k.querySelectorAll('.katex-base')].map((b) => b.getBoundingClientRect().width));
    if (need > room) k.style.fontSize = `${Math.floor((room / need) * 99) / 100}em`;
  }
  for (const s of document.querySelectorAll('.stmt, .prose, .pf')) {
    const h = s.getBoundingClientRect().height;
    if (h < height * (s.matches('.stmt') ? 0.25 : 0.15)) s.classList.add('whole');
    // A title alone on its line stays with the formula or the first item below it.
    const first = s.querySelector(':scope > p, :scope > div, :scope > ul, :scope > ol');
    if (!first || first.matches('p.runin') || !s.querySelector(':scope > .blk-title, :scope > .pf-title')) continue;
    const list = first.matches('ul, ol');
    const hold = document.createElement('div');
    hold.className = list ? 'lead-in' : 'whole';
    const upto = [...s.childNodes].slice(0, [...s.childNodes].indexOf(first) + (list ? 0 : 1));
    s.prepend(hold);
    hold.append(...upto);
  }
  // A short line that introduces a formula stays with it.
  for (const p of document.querySelectorAll('p:has(+ .eq):not(.runin)')) if (p.getBoundingClientRect().height < height * 0.06) p.classList.add('lead-in');
}

function connect(child) {
  const waiting = new Map();
  let n = 0, rest = [], dead;
  const fail = (e) => { dead ||= e; for (const w of waiting.values()) w.reject(e); waiting.clear(); };
  child.on('error', fail);
  child.on('exit', (code) => fail(new Error(`Chrome stopped while printing (${code})`)));
  child.stdio[3].on('error', fail);
  child.stdio[4].setEncoding('utf8').on('data', (d) => {
    if (!d.includes('\0')) { rest.push(d); return; }
    const parts = (rest.join('') + d).split('\0');
    rest = [parts.pop()];
    for (const part of parts) {
      const m = JSON.parse(part), w = waiting.get(m.id);
      if (!w) continue;
      waiting.delete(m.id);
      m.error ? w.reject(new Error(m.error.message)) : w.resolve(m.result);
    }
  });
  const send = (method, params = {}, sessionId) => new Promise((resolve, reject) => {
    if (dead) return reject(dead);
    waiting.set(++n, { resolve, reject });
    child.stdio[3].write(`${JSON.stringify({ id: n, method, params, sessionId })}\0`);
  });
  send.dead = () => dead;
  return send;
}

/** Writes <out>/<id>/<id>.pdf for each {id, title, body}. `link` turns the id of a linked proof into its address. */
export async function printAll(docs, out, link) {
  if (!docs.length) return;
  const fonts = ['500', '500-italic', '700', '700-italic'].map((f) => sheet('@fontsource/cmu-serif', `${f}.css`)).join('') + sheet('katex/dist', 'katex.min.css');
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'pdf-'));
  fs.writeFileSync(`${tmp}/fonts.css`, fonts);
  // The pages hold only this site's own markup, and Ubuntu's runners often refuse Chrome's sandbox.
  const child = spawn(browser(), ['--headless', '--remote-debugging-pipe', `--user-data-dir=${tmp}/profile`, '--no-first-run', '--no-default-browser-check',
    '--disable-gpu', '--disable-extensions', '--disable-background-networking', '--mute-audio', ...(process.platform === 'linux' ? ['--no-sandbox'] : []), 'about:blank'],
  { stdio: ['ignore', 'ignore', 'ignore', 'pipe', 'pipe'] });
  const send = connect(child);
  const timer = setTimeout(() => child.kill('SIGKILL'), 60000 + 20000 * docs.length);
  const todo = [...docs];
  const worker = async () => {
    const { targetId } = await send('Target.createTarget', { url: 'about:blank' });
    const { sessionId } = await send('Target.attachToTarget', { targetId, flatten: true });
    const tab = (method, params) => send(method, params, sessionId);
    await tab('Emulation.setEmulatedMedia', { media: 'print' });
    await tab('Emulation.setDeviceMetricsOverride', { width: WIDTH, height: HEIGHT, deviceScaleFactor: 1, mobile: false });
    for (let d; (d = todo.shift());) {
      const body = d.body.replace(MATHML, '').replace(/<nav class="contents"[\s\S]*?<\/nav>/, '')
        .replace(/color:(#[0-9A-F]{6})/g, (m, c) => (INK[c] ? `color:${INK[c]}` : m))
        .replace(/<a href="#([\w-]+)">([\s\S]*?)<\/a>/g, (_, id, t) => (link(id) ? `<a href="${esc(link(id))}">${t}</a>` : t));
      const file = `${tmp}/${d.id}.html`;
      fs.writeFileSync(file, `<!doctype html><html lang="en"><head><meta charset="utf-8"><title>${esc(d.title)}</title><link rel="stylesheet" href="fonts.css"><style>${CSS}</style></head><body><h1>${esc(d.title)}</h1>${body}</body></html>`);
      const url = pathToFileURL(file).href;
      await tab('Page.navigate', { url });
      for (;;) {
        const r = await tab('Runtime.evaluate', { expression: `location.href === ${JSON.stringify(url)} && document.readyState === 'complete'` }).catch((e) => { if (send.dead()) throw e; return {}; });
        if (r.result?.value) break;
        await new Promise((ok) => setTimeout(ok, 20));
      }
      const r = await tab('Runtime.evaluate', { expression: `(${fit})(${HEIGHT})`, awaitPromise: true });
      if (r.exceptionDetails) throw new Error(`${d.id}: ${r.exceptionDetails.exception?.description || r.exceptionDetails.text}`);
      const { data } = await tab('Page.printToPDF', { preferCSSPageSize: true, printBackground: true, generateTaggedPDF: true, generateDocumentOutline: true });
      fs.mkdirSync(path.join(out, d.id), { recursive: true });
      fs.writeFileSync(path.join(out, d.id, `${d.id}.pdf`), Buffer.from(data, 'base64'));
    }
  };
  try {
    await Promise.all(Array.from({ length: Math.min(4, docs.length) }, worker));
  } finally {
    if (child.pid && child.exitCode === null && !child.signalCode) {
      const gone = new Promise((ok) => child.once('exit', ok));
      send('Browser.close').catch(() => child.kill());
      await gone;
    }
    clearTimeout(timer);
    try { fs.rmSync(tmp, { recursive: true, force: true, maxRetries: 5 }); } catch { /* a leftover scratch folder is harmless */ }
  }
}
