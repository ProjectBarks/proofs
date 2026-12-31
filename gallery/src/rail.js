// A column of ticks at the page edge, one per entry in page order. Hover, focus or tap opens their
// titles, and typing there searches them. With a mouse the ticks swell along a curve beside the titles.

import { esc } from './markup.js';
import { createWave } from './wave.js';
const fold = (s) => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
const wordsOf = (s) => fold(s).match(/[a-z0-9]+/g) || [];

// Every typed word must start a word of the entry. Matches in the name count most.
export function search(items, query) {
  const q = wordsOf(query);
  if (!q.length) return [];
  const hits = [];
  for (const p of items) {
    const f = (p.fields ||= [[wordsOf(p.short), 8], [wordsOf(p.also ? `${p.title} ${p.also}` : p.title), 5], [wordsOf(p.topic), 3], [(p.words || '').split(' '), 1]]);
    let score = 0;
    for (const w of q) {
      let best = 0;
      for (const [ws, weight] of f) {
        if (weight === 1 && w.length < 3) continue;
        for (const x of ws) if (x.startsWith(w)) { best = Math.max(best, weight + (x === w ? 1 : 0)); if (x === w) break; }
      }
      if (!best) { score = 0; break; }
      score += best;
    }
    if (score) hits.push({ p, score });
  }
  return hits.sort((a, b) => b.score - a.score || b.p.importance - a.p.importance).map((h) => h.p);
}

function lit(text, query) {
  const q = wordsOf(query).sort((a, b) => b.length - a.length);
  return text.split(/([\p{L}\p{N}]+)/u).map((part, i) => {
    const w = i % 2 && q.find((w) => fold(part).startsWith(w));
    return w ? `<b>${esc(part.slice(0, w.length))}</b>${esc(part.slice(w.length))}` : esc(part);
  }).join('');
}

export function createRail(nav, { findWords, jumped }) {
  const [ticks, panel] = nav.children;
  const input = panel.querySelector('input'), count = panel.querySelector('.count'), list = panel.querySelector('.rail-list');
  input.placeholder = matchMedia('(pointer: coarse)').matches ? 'Search proofs' : 'Type to search';
  const roomy = matchMedia('(min-width: 641px)'), mouse = matchMedia('(hover: hover) and (pointer: fine)'), wave = createWave(ticks);
  const wide = () => nav.classList.contains('wide');
  let near = -1, glide = 0, aim = 0, over = null;
  let items = [], entries = [], links = [], hits = [], pick = 0, cur = -1, pinned = -1, pinY = 0, quiet = false, hover = false, shown;
  const isOpen = () => nav.classList.contains('open');
  const finding = () => input.value.trim() !== '';
  const center = (box, e) => { box.scrollTop = e.offsetTop - (box.clientHeight - e.offsetHeight) / 2; };
  const rove = (i) => links.forEach((a, k) => { a.tabIndex = k === i ? 0 : -1; });

  function mark(i) {
    if (i === cur) return;
    for (const [k, on] of [[cur, false], [i, true]]) {
      for (const e of [ticks.children[k], links[k]]) if (e) on ? e.setAttribute('aria-current', 'location') : e.removeAttribute('aria-current');
    }
    cur = i;
    if (!list.contains(document.activeElement)) rove(i);
    wave.redraw();
  }

  function light(i) {
    if (i === near) return;
    links[near]?.classList.remove('lit');
    near = i;
    links[i]?.classList.add('lit');
  }

  // Scrolls the list so the title of the tick under the pointer sits as far down the list as that tick is down the column.
  function follow(f) {
    const i = Math.floor(f), a = links[i], b = links[i + 1] || a;
    if (!a || finding()) return;
    const mid = (e) => e.offsetTop + e.offsetHeight / 2;
    aim = Math.max(0, Math.min(list.scrollHeight - list.clientHeight, mid(a) + (mid(b) - mid(a)) * (f - i) - (a.offsetHeight / 2 + (f / (links.length - 1)) * (list.clientHeight - a.offsetHeight))));
    if (glide) return;
    const step = () => {
      const d = aim - list.scrollTop;
      list.scrollTop = Math.abs(d) < 1.5 ? aim : list.scrollTop + d * 0.35 + Math.sign(d) * 0.5;
      glide = Math.abs(d) < 1.5 ? 0 : requestAnimationFrame(step);
    };
    glide = requestAnimationFrame(step);
  }
  const halt = () => { cancelAnimationFrame(glide); glide = 0; };

  function spy() {
    if (!entries.length) return;
    // A chosen entry stays current until the page moves, even when it cannot reach the top.
    if (pinned >= 0 && Math.abs(scrollY - pinY) < 2) return mark(pinned);
    pinned = -1;
    const end = scrollY > 0 && innerHeight + scrollY >= document.documentElement.scrollHeight - 2;
    let i = 0, hi = entries.length - 1;
    while (i < hi) {
      const mid = (i + hi + 1) >> 1;
      if (entries[mid].getBoundingClientRect().top <= innerHeight * 0.3) i = mid; else hi = mid - 1;
    }
    mark(end ? entries.length - 1 : i);
  }

  function browse() {
    hits = [];
    near = -1;
    nav.classList.remove('finding');
    panel.style.height = '';
    count.textContent = '';
    input.setAttribute('aria-expanded', false);
    input.removeAttribute('aria-activedescendant');
    list.removeAttribute('role');
    list.innerHTML = items.map((p, i) => `<a href="#${p.id}" data-i="${i}">${esc(p.short)}</a>`).join('');
    links = [...list.children];
    links[cur]?.setAttribute('aria-current', 'location');
    rove(cur);
    if (links[cur]) center(list, links[cur]);
  }

  function choose(k) {
    const all = [...list.querySelectorAll('a')];
    if (!all.length) return;
    pick = (k + all.length) % all.length;
    all.forEach((a, i) => a.setAttribute('aria-selected', i === pick));
    input.setAttribute('aria-activedescendant', all[pick].id);
    const a = all[pick];
    if (a.offsetTop < list.scrollTop) list.scrollTop = a.offsetTop;
    else if (a.offsetTop + a.offsetHeight > list.scrollTop + list.clientHeight) list.scrollTop = a.offsetTop + a.offsetHeight - list.clientHeight;
  }

  // The words inside entries load the first time the navigator opens.
  let full = false;
  const prepare = () => findWords().then((ok) => { if (ok && !full) { full = true; if (finding()) find(); } });

  function find() {
    if (!finding()) return browse();
    const q = input.value;
    hits = search(items, q);
    halt();
    // Holding the height keeps the search field still while matches come and go.
    if (!nav.classList.contains('finding') && wide()) panel.style.height = `${Math.max(panel.offsetHeight, Math.min(360, innerHeight * 0.6))}px`;
    nav.classList.add('finding');
    count.textContent = hits.length === 1 ? '1 match' : `${hits.length || 'No'} matches`;
    input.setAttribute('aria-expanded', true);
    input.removeAttribute('aria-activedescendant');
    list.setAttribute('role', 'listbox');
    list.innerHTML = hits.map((p, i) => `<a href="#${p.id}" id="hit-${i}" role="option" tabindex="-1" data-i="${items.indexOf(p)}">${lit(p.short, q)}${p.title !== p.short ? `<span>${lit(p.title, q)}</span>` : ''}</a>`).join('')
      || '<p class="none">No proof here matches that.</p>';
    list.scrollTop = 0;
    choose(0);
  }

  function set(open, byMouse = mouse.matches) {
    if (open === isOpen()) return;
    if (!open) {
      const was = finding();
      input.value = '';
      if (was) browse();
      if (document.activeElement === input) input.blur();
      halt();
      light(-1);
      wave.rest();
      over = null;
    }
    nav.classList.toggle('open', open);
    if (open) nav.classList.toggle('wide', byMouse && roomy.matches);
    ticks.setAttribute('aria-expanded', open);
    if (open) {
      prepare();
      rove(cur);
      center(list, links[cur]);
      if (wide()) { wave.measure(); wave.to(cur); }
    }
  }
  const focusTicks = () => { quiet = true; ticks.focus({ preventScroll: true }); quiet = false; };
  const startFind = () => { set(true, hover || mouse.matches); input.focus({ preventScroll: true }); };

  function jump(i, keyed) {
    const target = entries[i], hash = `#${target.id}`;
    if (location.hash !== hash) history.pushState(null, '', hash);
    jumped(items[i]);
    target.scrollIntoView({ behavior: 'instant' });
    pinned = i;
    pinY = scrollY;
    set(false);
    mark(i);
    if (keyed) { target.tabIndex = -1; target.focus({ preventScroll: true }); }
  }

  const onTicks = (e) => wide() && !panel.contains(e.target);
  function point(e) {
    if (e.pointerType !== 'mouse' || !isOpen() || !wide()) return;
    over = list.contains(e.target) ? e.clientY : null;
    if (onTicks(e)) {
      const f = wave.under(e.clientY);
      wave.to(f);
      if (!finding()) { light(Math.round(f)); follow(f); }
      return;
    }
    halt();
    light(-1);
    const a = e.target.closest?.('a');
    if (!a) return;
    const b = a.getBoundingClientRect();
    wave.to(Number(a.dataset.i) + (finding() ? 0 : (e.clientY - b.top) / b.height - 0.5));
  }
  list.addEventListener('scroll', () => {
    if (over === null || !isOpen() || finding()) return;
    const a = document.elementFromPoint(list.getBoundingClientRect().left + 20, over)?.closest('.rail-list a');
    if (a) wave.to(Number(a.dataset.i));
  }, { passive: true });
  list.addEventListener('focusin', (e) => { if (wide() && e.target.matches(':focus-visible')) wave.to(Number(e.target.dataset.i)); });
  nav.addEventListener('wheel', (e) => { if (isOpen() && onTicks(e)) { e.preventDefault(); halt(); list.scrollTop += e.deltaY; } }, { passive: false });

  nav.addEventListener('pointerenter', (e) => { if (e.pointerType === 'mouse') { hover = true; set(true, true); point(e); } });
  nav.addEventListener('pointerdown', (e) => { if (e.pointerType !== 'mouse' && !isOpen()) nav.classList.remove('wide'); });
  nav.addEventListener('pointermove', point);
  nav.addEventListener('pointerleave', (e) => {
    if (e.pointerType !== 'mouse') return;
    hover = false;
    over = null;
    if (!finding() && !list.querySelector(':focus-visible')) set(false);
  });
  ticks.addEventListener('focus', () => { if (!quiet && ticks.matches(':focus-visible')) set(true, true); });
  nav.addEventListener('click', (e) => {
    if (!onTicks(e) || !e.detail) { if (ticks.contains(e.target)) set(!isOpen(), false); return; }
    if (isOpen()) jump(Math.round(wave.under(e.clientY)), false); else set(true, true);
  });
  nav.addEventListener('focusout', (e) => { if (e.relatedTarget && !nav.contains(e.relatedTarget)) set(false); });
  document.addEventListener('pointerdown', (e) => {
    if (!isOpen() || nav.contains(e.target)) return;
    set(false);
    // The tap that dismisses the list should not also press what lies under it.
    if (e.pointerType !== 'mouse') {
      const eat = (c) => { c.preventDefault(); c.stopPropagation(); };
      addEventListener('click', eat, { capture: true, once: true });
      setTimeout(() => removeEventListener('click', eat, true), 500);
    }
  });

  // Typing over the navigator starts a search.
  document.addEventListener('keydown', (e) => {
    const at = document.activeElement;
    if (nav.hidden || e.key.length !== 1 || e.key === ' ' || e.ctrlKey || e.metaKey || e.altKey || e.isComposing) return;
    if (at === input || !(hover || nav.contains(at))) return;
    if (!nav.contains(at) && at.matches?.('input:not([type=range]), textarea, select, [contenteditable]')) return;
    e.preventDefault();
    startFind();
    if (e.key !== '/') { input.value += e.key; find(); }
  });
  input.addEventListener('input', find);

  nav.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && isOpen()) {
      set(false);
      if (!hover) focusTicks();
      return;
    }
    if (e.target === input && finding()) {
      if (e.key === 'ArrowDown' || e.key === 'ArrowUp') { e.preventDefault(); choose(pick + (e.key === 'ArrowDown' ? 1 : -1)); }
      else if (e.key === 'Enter') {
        e.preventDefault();
        const go = () => { if (isOpen() && finding() && hits[pick]) jump(items.indexOf(hits[pick]), true); };
        full ? go() : prepare().then(go);
      }
      return;
    }
    const all = [...list.querySelectorAll('a')], i = all.indexOf(document.activeElement);
    const step = { ArrowDown: 1, ArrowUp: -1, Home: -Infinity, End: Infinity }[e.key];
    if (!step || (i < 0 && Math.abs(step) !== 1)) return;
    e.preventDefault();
    set(true, true);
    const a = i < 0 ? links[cur] : all[Math.max(0, Math.min(all.length - 1, i + step))];
    rove(Number(a.dataset.i));
    a.focus();
  });

  list.addEventListener('click', (e) => {
    const a = e.target.closest('a');
    if (!a || e.metaKey || e.ctrlKey || e.shiftKey) return;
    e.preventDefault();
    jump(Number(a.dataset.i), a.matches(':focus-visible'));
  });

  addEventListener('scroll', spy, { passive: true });
  addEventListener('resize', () => { spy(); wave.measure(); wave.redraw(); });
  new ResizeObserver(spy).observe(nav.parentElement);

  const update = (view, next) => {
    pinned = -1;
    if (view !== shown) {
      set(false);
      wave.clear();
      shown = view;
      cur = -1;
      items = next;
      entries = items.map((p) => p.el);
      nav.style.visibility = '';
      ticks.replaceChildren(...items.map(() => document.createElement('i')));
      nav.hidden = items.length < 2;
      browse();
    }
    spy();
  };
  // The page shifted to keep its place; a chosen entry stays chosen.
  update.moved = () => { if (pinned >= 0) pinY = scrollY; };
  return update;
}
