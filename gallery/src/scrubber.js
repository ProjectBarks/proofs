// A progress bar split into chapters, with a preview of the frame under the pointer.
import { esc } from './markup.js';
import { createStage } from './player.js';

const clamp = (v) => Math.min(1, Math.max(0, v));
const SNAP = 7; // pixels within which a click lands on the start of a chapter
let shut = null; // closes the one chapter list that is open

// The first and last moments of a chapter at which its drawing holds still, clear of any fade.
function settled(scene, from, to) {
  const segs = scene.segments.filter(([s]) => s >= from * 1000 - 20 && s < to * 1000 - 20);
  const still = ([, , list]) => scene.lists[list].length > 0 && scene.lists[list].every((id) => id >= 0);
  const held = segs.filter(still).map(([s]) => Math.min(to - 0.05, s / 1000 + 0.05));
  const end = segs.at(-1);
  return { first: held[0] ?? from, last: end && !still(end) && held.length ? held.at(-1) : to - 0.1 };
}

export function createScrubber(fig, stage, chapters, { clock, pace, seek, jump, toggle, sections = [] }) {
  const $ = (s) => fig.querySelector(s);
  const bar = $('.scrub'), knob = $('.knob'), els = [...$('.segs').children];
  const now = $('.now'), nowBtn = $('.now-name'), list = $('.now-list');
  const D = stage.duration, thumb = (c) => createStage(c, null, stage.scene);
  const parts = (chapters.length ? chapters : [{ title: '', time: 0 }]).map((c, i, all) => {
    const end = all[i + 1]?.time ?? D, [ahead, done] = els[i].querySelectorAll('i'), { first, last } = settled(stage.scene, c.time, end);
    const of = sections.findLastIndex((s) => c.time + 0.02 >= s.time);
    return { ...c, of, len: end - c.time, ahead, done, filled: 0, ready: Math.min(first, c.time + 3.5), last };
  });
  const at = (t) => parts.reduce((cur, c, i) => (t + 0.02 >= c.time ? i : cur), 0);
  const share = (c, v) => clamp((v - c.time) / c.len);
  const say = (v) => clock(v / pace);
  // In a merged animation each chapter belongs to a section.
  const spans = [...fig.querySelectorAll('.spans button')];
  const heading = (s) => `${s.n ? `<b>${s.n}</b>` : ''}${esc(s.label)}`;
  const rows = () => [...list.querySelectorAll('button')];
  // Chapters open by clearing the stage, so their first moments preview the first finished drawing.
  const frame = (t) => { const c = parts[at(t)]; return Math.min(D, Math.max(t, c.ready, c.time + 0.03)); };

  let t = 0, shown = -1, within = -1, spoken = '', over = -1, drag = false, touch = null, keyTimer, peek, peekTime, peekName, mini, drawn = -1;

  function build() {
    peek = document.createElement('div');
    peek.className = 'peek';
    peek.setAttribute('aria-hidden', 'true');
    peek.innerHTML = `<canvas width="448" height="252"></canvas>${sections.length ? '<div class="peek-of"></div>' : ''}<div class="peek-name"><span></span><b></b></div>`;
    bar.append(peek);
    [peekTime, peekName] = peek.lastChild.children;
    mini = thumb(peek.firstChild);
    peek.getBoundingClientRect(); // lets the first appearance fade in
  }

  function show(v) {
    if (!peek) build();
    const i = at(v);
    if (i !== over) {
      els[over]?.classList.remove('over');
      els[i].classList.add('over');
      peekName.textContent = parts[i].title;
      if (sections.length) peek.children[1].innerHTML = heading(sections[parts[i].of]);
      over = i;
    }
    peekTime.textContent = say(v);
    for (const c of parts) c.ahead.style.transform = `scaleX(${share(c, v)})`;
    const f = frame(v);
    if (f !== drawn) { drawn = f; mini.draw(f); }
    const W = bar.clientWidth, w = peek.offsetWidth;
    peek.style.left = `${Math.min(W - w, Math.max(0, (v / D) * W - w / 2))}px`;
    bar.classList.add('peeking');
  }
  function hide() {
    clearTimeout(keyTimer);
    if (over < 0) return;
    els[over].classList.remove('over');
    over = -1;
    for (const c of parts) c.ahead.style.transform = '';
    bar.classList.remove('peeking');
  }
  function point(e) {
    const r = bar.getBoundingClientRect(), x = clamp((e.clientX - r.left) / r.width) * D;
    const near = parts.find((c) => c.time > 0 && (Math.abs(c.time - x) / D) * r.width < SNAP);
    return near ? near.time : x;
  }
  const move = (e) => { const v = point(e); seek(v); show(v); };
  const grab = (e) => { drag = true; touch = null; bar.setPointerCapture(e.pointerId); move(e); };

  bar.addEventListener('pointerdown', (e) => {
    if (e.button) return;
    // A finger may be starting to scroll the page, so it waits for a sideways move or a tap.
    if (e.pointerType === 'touch') touch = { x: e.clientX, y: e.clientY };
    else grab(e);
  });
  bar.addEventListener('pointermove', (e) => {
    if (drag) move(e);
    else if (touch) {
      const dx = Math.abs(e.clientX - touch.x), dy = Math.abs(e.clientY - touch.y);
      if (dx > 6 && dx > dy) grab(e);
    } else if (e.pointerType !== 'touch') show(point(e));
  });
  bar.addEventListener('pointerup', (e) => {
    if (touch) { touch = null; seek(point(e)); }
    if (!drag) return;
    drag = false;
    const r = bar.getBoundingClientRect();
    if (e.pointerType === 'touch' || e.clientY < r.top || e.clientY > r.bottom || e.clientX < r.left || e.clientX > r.right) hide();
  });
  bar.addEventListener('pointercancel', () => { drag = false; touch = null; hide(); });
  bar.addEventListener('pointerleave', () => { if (!drag) hide(); });
  bar.addEventListener('blur', () => { if (!drag) hide(); });
  // Recording scripts still seek the way the old range input did.
  bar.addEventListener('input', () => seek(Math.min(D, Math.max(0, Number(bar.value) || 0))));
  bar.addEventListener('keydown', (e) => {
    if (e.metaKey) return;
    const i = at(t), step = 5 * pace;
    const prev = t - parts[i].time > 2 ? i : Math.max(0, i - 1), next = Math.min(parts.length - 1, i + 1);
    const byChapter = e.ctrlKey || e.altKey || e.shiftKey;
    const to = {
      ArrowLeft: byChapter ? parts[prev].time : t - step, ArrowRight: byChapter ? parts[next].time : t + step,
      ArrowDown: t - step, ArrowUp: t + step, PageDown: parts[prev].time, PageUp: parts[next].time, Home: 0, End: D,
    }[e.key];
    if (e.key === ' ' || e.key === 'Enter') { e.preventDefault(); toggle(); return; }
    if (e.key === 'Escape') hide();
    if (to === undefined) return;
    e.preventDefault();
    seek(Math.min(D, Math.max(0, to)));
    show(t);
    clearTimeout(keyTimer);
    keyTimer = setTimeout(hide, 1400);
  });

  // The title of the current chapter opens the list of all chapters.
  const mark = () => rows().forEach((b, i) => (i === shown ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current')));
  const outside = (e) => {
    if (now.contains(e.target)) return;
    close();
    // The press that dismisses the list should not also pause the animation under it.
    if (e.target === $('.stage canvas')) {
      const eat = (c) => c.stopImmediatePropagation();
      e.target.addEventListener('click', eat, { capture: true, once: true });
      setTimeout(() => e.target.removeEventListener('click', eat, true), 500);
    }
  };
  const escape = (e) => { if (e.key === 'Escape') { close(); nowBtn.focus({ preventScroll: true }); } };
  function close() {
    if (!list || list.hidden) return;
    list.hidden = true;
    nowBtn.setAttribute('aria-expanded', false);
    document.removeEventListener('pointerdown', outside, true);
    document.removeEventListener('keydown', escape);
    shut = null;
  }
  function open() {
    shut?.();
    hide();
    if (!list.children.length) {
      list.innerHTML = parts.map((c, i) => `${c.of >= 0 && c.of !== parts[i - 1]?.of ? `<div class="now-of">${heading(sections[c.of])}</div>` : ''}<button type="button" data-i="${i}"><canvas width="224" height="126" aria-hidden="true"></canvas><span>${esc(c.title)}</span><small>${say(c.time)}</small></button>`).join('');
      rows().forEach((b, i) => thumb(b.firstChild).draw(parts[i].last));
    }
    list.hidden = false;
    list.classList.remove('below');
    list.style.cssText = '';
    // Open the list above the progress bar, however tall the labels under the bar are.
    const box = fig.getBoundingClientRect(), row = now.getBoundingClientRect();
    list.style.setProperty('--lift', `${Math.ceil(row.top - bar.getBoundingClientRect().top) + 2}px`);
    // Keep the list inside the figure and on screen.
    const r = list.getBoundingClientRect();
    if (r.right > box.right) list.style.left = `${parseFloat(getComputedStyle(list).left) - (r.right - box.right)}px`;
    const up = r.bottom - 8, down = innerHeight - row.bottom - 8;
    if (r.height > up && up < 200 && down > up) { list.classList.add('below'); list.style.maxHeight = `${Math.min(r.height, down)}px`; }
    else if (r.height > up) list.style.maxHeight = `${up}px`;
    nowBtn.setAttribute('aria-expanded', true);
    mark();
    const cur = rows()[shown];
    list.scrollTop = cur.offsetTop - list.clientHeight / 2 + cur.offsetHeight / 2;
    document.addEventListener('pointerdown', outside, true);
    document.addEventListener('keydown', escape);
    shut = close;
  }
  if (nowBtn) {
    nowBtn.disabled = false;
    nowBtn.addEventListener('click', (e) => {
      if (!list.hidden) return close();
      open();
      if (e.detail === 0) rows()[shown].focus({ preventScroll: true });
    });
    list.addEventListener('click', (e) => {
      const b = e.target.closest('button');
      if (!b) return;
      close();
      jump(parts[b.dataset.i].time);
      if (e.detail === 0) nowBtn.focus({ preventScroll: true });
    });
    now.addEventListener('keydown', (e) => {
      const d = { ArrowDown: 1, ArrowUp: -1 }[e.key];
      if (list.hidden || !d) return;
      e.preventDefault();
      const all = rows(), k = all.indexOf(document.activeElement);
      all[k < 0 ? shown : Math.min(all.length - 1, Math.max(0, k + d))].focus();
    });
    now.addEventListener('focusout', (e) => { if (e.relatedTarget && !now.contains(e.relatedTarget)) close(); });
  }

  spans.forEach((b, i) => { b.disabled = false; b.addEventListener('click', () => jump(sections[i].time)); });

  const update = (v) => {
    t = v;
    for (const c of parts) {
      const f = share(c, v);
      if (f !== c.filled) { c.filled = f; c.done.style.transform = `scaleX(${f})`; }
    }
    knob.style.left = `${(v / D) * 100}%`;
    const i = at(v), words = `${say(v)} of ${say(D)}${parts[i].title ? `, ${parts[i].title}` : ''}${sections.length ? `, ${sections[parts[i].of].label}` : ''}`;
    if (words !== spoken) {
      spoken = words;
      bar.setAttribute('aria-valuenow', v.toFixed(1));
      bar.setAttribute('aria-valuetext', words);
    }
    if (i !== shown) {
      shown = i;
      if (parts[i].of !== within) {
        spans[within]?.removeAttribute('aria-current');
        within = parts[i].of;
        spans[within].setAttribute('aria-current', 'true');
      }
      if (!nowBtn) return;
      nowBtn.firstChild.textContent = parts[i].title;
      nowBtn.setAttribute('aria-label', `Chapter: ${parts[i].title}. Show all chapters`);
      if (!list.hidden) mark();
    }
  };
  update.close = () => { close(); hide(); };
  return update;
}
