// Keeps one animation in view while its proof is read, and plays the scene that matches the passage.
import { player } from './controls.js';
import { dockTools } from './markup.js';

const LINE = 0.42; // a passage takes over once its top passes this share of the screen height
const GAP = 48, EDGE = 32, NARROWEST = 400, WIDEST = 760, COLUMN = 680;
const EASE = 'cubic-bezier(.16, 1, .3, 1)';
const calm = matchMedia('(prefers-reduced-motion: reduce)');
const roomy = matchMedia('(min-width: 900px)'); // as in style.css
const body = document.body;

const make = (tag, cls, html = '') => Object.assign(document.createElement(tag), { className: cls, innerHTML: html });
const here = make('i', 'here'), snap = make('div', 'snap', '<span>Release to read side by side</span>');
here.setAttribute('aria-hidden', 'true');
snap.setAttribute('aria-hidden', 'true');

let kept = null, split = false, mode = '', spot = null, drag = null;

const width = () => document.documentElement.clientWidth;
const room = () => (width() - COLUMN) / 2 - GAP - EDGE;
const box = (el) => el.getBoundingClientRect();
const animate = (el, frames, duration) => el.animate(calm.matches ? [{ opacity: 0.4 }, { opacity: 1 }] : frames, { duration, easing: EASE });

// ---------- Which passage is being read ----------

const papers = () => [...kept.entry.querySelectorAll('.more:not([hidden]) .paper')];
const leaves = (paper) => [...paper.querySelectorAll('p, li, .eq, h4')];

function follow() {
  if (!kept) return;
  const e = box(kept.entry);
  if (e.bottom < 0 || e.top > innerHeight) return release();
  if (mode === 'margin') dodge();
  const marks = papers().flatMap((p) => [...p.querySelectorAll('[data-scene]')]);
  if (!marks.length) return;
  // Near the end of the page the line slides down, so the last passage is reached too.
  const left = document.documentElement.scrollHeight - innerHeight - scrollY;
  const line = innerHeight * LINE + Math.max(0, innerHeight * (1 - LINE) - left);
  let i = 0;
  marks.forEach((m, k) => { if (box(m).top <= line) i = k; });
  const el = marks[i], paper = el.closest('.paper'), next = marks[i + 1];
  let end = el;
  for (const l of leaves(paper)) {
    if (next && (next.contains(l) || next.compareDocumentPosition(l) & Node.DOCUMENT_POSITION_FOLLOWING)) break;
    end = l;
  }
  const top = box(paper).top, a = box(el).top - top;
  if (here.parentNode !== paper) paper.append(here);
  here.style.transform = `translateY(${a}px)`;
  here.style.height = `${Math.max(0, box(end).bottom - top - a)}px`;
  if (el === kept.current) return;
  kept.current = el;
  kept.side.show(...el.dataset.scene.split(' ').map(Number));
}

// ---------- Where the animation sits ----------

// Centered on screen, but kept below the page's own animation while that is in view.
function dodge() {
  kept.dock.style.top = `${Math.max((innerHeight - kept.dock.offsetHeight) / 2, box(kept.fig).bottom + 24)}px`;
}
function moveTo(x, y) {
  const { dock } = kept;
  const at = { x: Math.max(8, Math.min(width() - dock.offsetWidth - 8, x)), y: Math.max(8, Math.min(innerHeight - dock.offsetHeight - 8, y)) };
  Object.assign(dock.style, { left: `${at.x}px`, top: `${at.y}px` });
  return at;
}
function place(next) {
  // Keep the passage in view where it was while the column changes width.
  const anchor = next !== mode && (next === 'split' || mode === 'split')
    && [...kept.entry.querySelectorAll('.entry > h2, .part > *, .sec-head, .row, .paper :is(p, li, .eq, h4)')].find((l) => l.getClientRects().length && box(l).bottom > innerHeight * 0.3);
  const was = anchor && box(anchor).top;
  mode = next;
  body.classList.toggle('split', mode === 'split');
  const { dock } = kept;
  dock.dataset.mode = mode;
  dock.style.cssText = '';
  if (mode === 'margin') {
    const w = Math.min(WIDEST, room());
    Object.assign(dock.style, { width: `${w}px`, left: `${width() / 2 + COLUMN / 2 + GAP + (room() - w) / 2}px` });
    dodge();
  } else if (mode === 'floating') {
    moveTo(spot ? spot.x : width() - dock.offsetWidth - 24, spot ? spot.y : innerHeight - dock.offsetHeight - 24);
  }
  if (anchor) scrollBy({ top: box(anchor).top - was, behavior: 'instant' });
}
const wanted = () => (room() >= NARROWEST ? 'margin' : split ? 'split' : 'floating');

// Carries the animation, and the text beside it, from where they were.
function glide(change) {
  const { dock, entry } = kept, f = dock.firstChild, app = document.getElementById('app');
  const a = box(f), t = box(entry).left;
  change();
  const dx = t - box(entry).left;
  if (dx) animate(app, [{ transform: `translateX(${dx}px)` }, { transform: 'none' }], 450);
  if (dock.hidden) return;
  if (a.width) {
    const c = box(f);
    animate(f, [{ transformOrigin: '0 0', transform: `translate(${a.left - c.left}px, ${a.top - c.top}px) scale(${a.width / c.width})` }, { transformOrigin: '0 0', transform: 'none' }], 450);
  } else animate(dock, [{ opacity: 0, transform: mode === 'floating' ? 'translateY(12px) scale(.97)' : 'translateX(-16px)' }, { opacity: 1, transform: 'none' }], 300);
}

// ---------- Actions ----------

function setSplit(on, focus) {
  split = on;
  glide(() => place(wanted()));
  follow();
  if (focus) kept.dock.querySelector(`[data-to="${on ? 'float' : 'split'}"]`).focus({ preventScroll: true });
}

export function release() {
  if (!kept) return;
  kept.side.stop();
  kept.button.setAttribute('aria-pressed', false);
  kept.dock.hidden = true;
  here.remove();
  drag = null;
  split = false;
  body.classList.remove('snapping');
  glide(() => place(''));
  kept = null;
}

/** `film` is the player of `fig`. `open` unfolds the proof that goes with it. */
export function attach(fig, title, film, open) {
  const button = fig.querySelector('.keep');
  let mine;
  button.disabled = false;
  button.addEventListener('click', () => {
    if (kept && kept === mine) return release();
    release();
    mine ||= build(fig, title, film, button);
    open();
    film.stop();
    kept = mine;
    mine.current = null;
    button.setAttribute('aria-pressed', true);
    glide(() => { mine.dock.hidden = false; place(wanted()); });
    follow();
  });
}

function build(fig, title, film, button) {
  const dock = make('aside', 'dock'), copy = fig.cloneNode(true);
  dock.setAttribute('aria-label', `Animation that follows the proof: ${title}`);
  dock.hidden = true;
  for (const x of copy.querySelectorAll('figcaption, .keep, .peek')) x.remove();
  for (const x of copy.querySelectorAll('.say > .on')) x.classList.remove('on');
  copy.querySelector('.scrub').classList.remove('peeking');
  copy.querySelector('.idle').classList.add('on');
  copy.querySelector('.speed').before(document.createRange().createContextualFragment(dockTools));
  dock.append(copy);
  body.append(snap, dock);
  const mine = { dock, fig, button, entry: fig.closest('.entry'), side: player(copy, title, film.raw, film.pace, film) };

  dock.addEventListener('click', (e) => {
    const to = e.target.closest('[data-to]')?.dataset.to;
    if (to === 'off') {
      const back = box(button).bottom > 0 ? button : kept.current || button;
      release();
      if (e.detail) return;
      if (back !== button) back.tabIndex = -1;
      back.focus({ preventScroll: true });
    }
    else if (to) setSplit(to === 'split', !e.detail);
  });
  dock.addEventListener('pointerdown', (e) => {
    if (drag || mode !== 'floating' || e.button || e.target.closest('button, .scrub, input, .now-list')) return;
    const r = box(dock);
    drag = { dx: e.clientX - r.left, dy: e.clientY - r.top, x: e.clientX, y: e.clientY, moved: false, id: e.pointerId };
    e.preventDefault();
  });
  // Pieces of a long proof arrive one after another.
  new ResizeObserver(() => { if (kept === mine) follow(); }).observe(mine.entry);
  return mine;
}

// ---------- Dragging the floating panel ----------

addEventListener('pointermove', (e) => {
  if (!drag || e.pointerId !== drag.id) return;
  if (!drag.moved && Math.hypot(e.clientX - drag.x, e.clientY - drag.y) < 4) return;
  if (!drag.moved) { drag.moved = true; kept.dock.setPointerCapture(drag.id); kept.dock.classList.add('dragging'); }
  spot = moveTo(e.clientX - drag.dx, e.clientY - drag.dy);
  body.classList.toggle('snapping', e.clientX > width() - 48);
});
function drop(e) {
  if (!drag || e.pointerId !== drag.id) return;
  const { dock } = kept;
  if (drag.moved) {
    // Letting go after a drag is not a click on the animation.
    const eat = (c) => c.stopPropagation();
    dock.addEventListener('click', eat, true);
    setTimeout(() => dock.removeEventListener('click', eat, true));
  }
  drag = null;
  dock.classList.remove('dragging');
  const snaps = body.classList.contains('snapping') && e.type === 'pointerup';
  body.classList.remove('snapping');
  if (snaps) { spot = null; setSplit(true); }
}
addEventListener('pointerup', drop);
addEventListener('pointercancel', drop);
addEventListener('scroll', follow, { passive: true });
addEventListener('resize', () => {
  if (!kept) return;
  if (!roomy.matches) return release();
  place(wanted());
  follow();
});

/** Called when a proof is folded away. */
export function folded(entry) {
  if (kept?.entry === entry && !papers().some((p) => p.querySelector('[data-scene]'))) release();
}
