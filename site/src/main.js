import { esc } from './markup.js';
import { createRail } from './rail.js';
import { share } from './share.js';

const PACE = 0.75; // scene seconds per real second at normal speed

const app = document.getElementById('app');
const { words, novel, entries, alone } = JSON.parse(document.getElementById('index').textContent);
const header = app.querySelector('.top');
const views = Object.fromEntries([...app.querySelectorAll('main')].map((m) => [m.dataset.view, m]));
const lists = { novel: entries.slice(0, novel), rediscovered: entries.slice(novel) };
const byId = new Map(entries.map((p) => [p.id, p]));
// The id of an entry that was combined into another leads to its section there.
const inside = new Map(entries.flatMap((p) => (p.parts || []).map((s) => [s.id, p])));
const byEl = new Map();
for (const [v, list] of Object.entries(lists)) {
  [...(views[v]?.querySelectorAll('.entry') || [])].forEach((el, i) => {
    const p = list[i];
    Object.assign(p, { el, i, view: v, rediscovered: v === 'rediscovered', short: p.short || p.title, ready: !p.chunk });
    byEl.set(el, p);
  });
}

const cache = new Map();
function get(file) {
  if (!cache.has(file)) {
    const job = fetch(`${alone ? '..' : '.'}/assets/${file}.json`).then((r) => {
      if (!r.ok) throw new Error(r.status);
      return r.json();
    });
    job.catch(() => cache.delete(file));
    cache.set(file, job);
  }
  return cache.get(file);
}

// ---------- Holding the reader's place while entries fill in ----------

let view = 'novel', held = null, heldY = 0, heldAt = 0, flight = null, spot = '';

// A rough height for an entry that has not loaded, from the length of its text.
function guess(p) {
  const [fixed, text, facts, secs = 0] = p.size;
  const W = document.documentElement.clientWidth, narrow = innerWidth <= 640;
  const col = Math.min(680, W - (narrow ? 50 : 64)), body = narrow ? 18 : 20, small = narrow ? 16 : 17;
  const tall = (n, width, f, lead) => ((n * f * 0.44) / width) * f * lead;
  const stage = (!p.rediscovered && p.scene ? 1 : 0) * ((Math.min(896, W - (narrow ? 42 : 64)) * 9) / 16 + (narrow ? 4 : 0));
  return fixed + (narrow ? 65 * secs : 0) + stage + tall(text, col, body, 1.6) + tall(facts, narrow ? col : col - 80, small, 1.5) + (narrow ? 110 : 24);
}
const reserve = () => { for (const p of entries) if (!p.ready) p.el.style.height = `${Math.round(guess(p) + (p.i ? (p.rediscovered ? 41 : 73) : 0))}px`; };

const place = (p) => (spot && p.ready && document.getElementById(spot)) || p.el;
function pin() {
  place(held).scrollIntoView({ behavior: 'instant' });
  heldY = scrollY;
  heldAt = place(held).getBoundingClientRect().top;
  rail.moved();
}
// The browser may shift the scroll itself to keep the held entry still while fonts load. Only the reader moves it away.
const stays = () => Math.abs(scrollY - heldY) < 2 || Math.abs(place(held).getBoundingClientRect().top - heldAt) < 2;

function steady(change) {
  if (held && !stays()) held = null;
  const a = held || (scrollY > 0 && lists[view].find((p) => p.el.getBoundingClientRect().bottom > 0));
  const before = a && a.el.getBoundingClientRect().top;
  change();
  if (held) return pin();
  const d = a ? a.el.getBoundingClientRect().top - before : 0;
  if (Math.abs(d) >= 0.5) {
    scrollBy({ top: d, behavior: 'instant' });
    heldY = scrollY;
    rail.moved();
  }
}

// ---------- Entries ----------

const near = new Set();
let docking = null;
const later = [];

function fill(batch) {
  // Moving the page mid-glide would cut the glide short, so other entries wait until it lands.
  const now = batch.filter(([p]) => !p.ready && (!flight || p === flight));
  const wait = flight ? batch.filter(([p]) => !p.ready && p !== flight) : [];
  if (wait.length) later.push(() => fill(wait));
  if (!now.length) return;
  const put = () => {
    for (const [p, html] of now) {
      p.el.innerHTML = html;
      p.el.id = p.id;
      p.el.classList.remove('wait');
      p.el.style.height = '';
      p.ready = true;
      scout.unobserve(p.el);
      near.delete(p);
    }
  };
  flight ? put() : steady(put);
  for (const [p] of now) wire(p);
}

function load(p) {
  if (!p || p.ready) return Promise.resolve();
  // Small entries share a file and fill in together.
  return (p.job ||= get(p.chunk).then((c) => fill(Object.entries(c).map(([id, html]) => [byId.get(id), html])), () => {
    p.job = null;
    p.el.id = p.id;
    p.el.innerHTML = `<h2>${esc(p.title)}</h2><p>This entry did not load. Reload the page to try again.</p>`;
  }));
}

function wire(p) {
  for (const fig of p.el.querySelectorAll('figure')) watch.observe(fig);
}
const piece = (el, p) => (el.dataset.k === undefined ? p : p.parts[el.dataset.k]);

const watch = new IntersectionObserver((seen) => {
  for (const e of seen) {
    if (!e.isIntersecting) continue;
    const fig = e.target, p = byEl.get(fig.closest('.entry')), { scene } = p;
    watch.unobserve(fig);
    Promise.all([import('./controls.js'), get(scene), fig.querySelector('.keep') && import('./dock.js')])
      .then(([{ player }, raw, dock]) => {
        cache.delete(scene);
        const film = player(fig, p.title, raw, PACE);
        if (!dock) return;
        docking = dock;
        dock.attach(fig, p.title, film, () => {
          const all = [...p.el.querySelectorAll('.disclose[data-scenes]')];
          if (!all.some((b) => b.getAttribute('aria-expanded') === 'true')) unfold(all[0], true);
        });
      })
      .catch(() => { fig.querySelector('.idle').textContent = 'The animation did not load. Reload the page to try again.'; });
  }
}, { rootMargin: '600px' });

const scout = new IntersectionObserver((seen) => {
  for (const e of seen) {
    const p = byEl.get(e.target);
    if (e.isIntersecting) { near.add(p); if (!flight) load(p); } else near.delete(p);
  }
}, { rootMargin: '1600px 0px' });

// ---------- Proofs behind a toggle ----------

const proofOf = (p) => get(p.proof);
// Long proofs go in a few blocks at a time, so the first ones show at once and the page stays responsive.
async function pour(paper, html) {
  const blocks = html.split(/\n(?=<div class="blk )/);
  paper.textContent = '';
  for (let i = 0, n = 0; i < blocks.length; i++) {
    paper.insertAdjacentHTML('beforeend', (i ? '\n' : '') + blocks[i]);
    n += blocks[i].length;
    if (n > 40000 && i < blocks.length - 1) { n = 0; await new Promise((r) => setTimeout(r)); }
  }
}
function reveal(p, box) {
  if (!p.proof || p.shown) return;
  p.shown = true;
  const paper = box.querySelector('.paper');
  const wait = setTimeout(() => { paper.innerHTML = '<p>Loading the proof</p>'; }, 150);
  proofOf(p).then((html) => { clearTimeout(wait); cache.delete(p.proof); pour(paper, html); }, () => {
    clearTimeout(wait);
    p.shown = false;
    paper.innerHTML = '<p>The proof did not load. Close it and open it again to retry.</p>';
  });
}
const owner = (e) => { const b = e.target.closest?.('.disclose'); return b && [b, piece(b, byEl.get(b.closest('.entry')))]; };
for (const type of ['pointerover', 'focusin', 'touchstart']) {
  app.addEventListener(type, (e) => { const o = owner(e); if (o && o[1].proof && !o[1].shown) proofOf(o[1]).catch(() => {}); }, { passive: true });
}
app.addEventListener('click', (e) => {
  const s = e.target.closest?.('.share');
  if (s) return share(s, byEl.get(s.closest('.entry')).title);
  const go = e.target.closest?.('[data-go]');
  if (go) {
    held = null;
    const paper = go.closest('.paper'), to = () => paper.querySelector(`[data-part="${go.dataset.go}"]`);
    // Later parts may still be arriving.
    const jump = (n) => (to() ? to().scrollIntoView() : n && setTimeout(() => jump(n - 1), 50));
    return jump(100);
  }
  const link = e.target.closest?.('.entry a[href^="#"]');
  if (link && !alone && link.hash === location.hash && !e.metaKey && !e.ctrlKey && !e.shiftKey) { e.preventDefault(); return route(false); }
  const o = owner(e);
  if (!o) return;
  unfold(o[0], o[0].getAttribute('aria-expanded') !== 'true');
});
function unfold(b, on) {
  const entry = b.closest('.entry'), body = document.getElementById(b.getAttribute('aria-controls'));
  held = null;
  body.hidden = !on;
  b.setAttribute('aria-expanded', on);
  if (on) reveal(piece(b, byEl.get(entry)), body);
  else docking?.folded(entry);
}

// ---------- Moving around the page ----------

let wordsJob;
const findWords = () => (wordsJob ||= get(words).then((w) => { for (const p of entries) { p.words = w[p.id]; p.fields = null; } return true; }, () => { wordsJob = null; return false; }));

function aim(p, at = '') {
  held = p;
  spot = at;
  const list = lists[p.view];
  for (const q of [p, list[p.i + 1], list[p.i - 1]]) load(q);
}

// Fonts and late content above a chosen entry must not push it away.
new ResizeObserver(() => {
  if (held && !flight && stays()) pin();
}).observe(app);

function land() {
  if (!flight) return;
  const p = flight;
  flight = null;
  clearTimeout(settle);
  if (held === p) pin();
  later.splice(0).forEach((f) => f());
  for (const q of near) load(q);
}
let settle;
const calm = (ms) => { clearTimeout(settle); settle = setTimeout(land, ms); };

addEventListener('scroll', () => {
  if (flight) calm(150);
  else if (held && !stays()) held = null;
}, { passive: true });
for (const type of ['wheel', 'touchmove', 'keydown']) addEventListener(type, () => { if (flight) { held = null; land(); } }, { passive: true });

const rail = createRail(app.querySelector('.rail'), {
  findWords,
  jumped(p) {
    flight = null;
    clearTimeout(settle);
    aim(p);
    later.splice(0).forEach((f) => f());
    pin();
  },
});

function show(v) {
  if (v !== view) docking?.release();
  view = v;
  for (const [k, m] of Object.entries(views)) m.hidden = k !== v;
  for (const a of header.querySelectorAll('.tabs a')) {
    if (a.dataset.view === v) a.setAttribute('aria-current', 'page');
    else a.removeAttribute('aria-current');
  }
}

function route(first) {
  let id = '';
  try { id = decodeURIComponent(location.hash.slice(1)); } catch { /* a malformed link opens the top */ }
  const target = byId.get(id) || inside.get(id), at = inside.has(id) ? id : '';
  const v = Object.hasOwn(views, id) ? id : target ? target.view : 'novel';
  const glide = target && !first && v === view;
  if (flight) { held = null; land(); }
  held = null;
  show(v);
  if (target) {
    if (glide) { flight = target; aim(target, at); place(target).scrollIntoView(); calm(400); }
    else {
      aim(target, at);
      pin();
      if (first) load(target).then(() => app.classList.remove('going'));
    }
  } else {
    scrollTo({ top: 0, behavior: 'instant' });
    if (v === 'rediscovered') load(lists[v][0]);
  }
  if (!target) app.classList.remove('going');
  rail(v, lists[v]);
}

// Start on the other section as soon as the reader reaches for its tab.
header.addEventListener('pointerover', (e) => { const v = e.target.closest('a')?.dataset.view; if (v) load(lists[v][0]); });

for (const p of entries) p.ready ? wire(p) : scout.observe(p.el);
if (alone) {
  view = entries[0].view;
  rail(view, entries);
  // A link to a place on this page stays there while fonts and the animation settle.
  const at = location.hash.slice(1);
  if (at && document.getElementById(at)?.closest('.entry')) { aim(entries[0], at); pin(); }
} else {
  reserve();
  let width = innerWidth;
  addEventListener('resize', () => { if (innerWidth !== width) { width = innerWidth; steady(reserve); } });
  addEventListener('hashchange', () => route(false));
  route(true);
}
