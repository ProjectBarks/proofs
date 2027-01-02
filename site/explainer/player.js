// The controls of one narrated explainer. The engine, built from manim-web, draws the scene live and plays the
// voice. The progress bar, the chapter list and the pin are the gallery's own.
import { createScrubber } from './scrubber.js';

const BASE = import.meta.url.replace(/[^/]*$/, '');
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const calm = matchMedia('(prefers-reduced-motion: reduce)');
const roomy = matchMedia('(min-width: 900px)'); // where the gallery can pin

// One choice of sound and captions for every explainer on the page.
let soundOn = true, level = 100, captions = false;
const players = [];
const tell = () => players.forEach((p) => p.show());
document.addEventListener('pointerdown', (e) => { for (const p of players) if (!p.audio.contains(e.target)) p.hide(); });

// Each loaded engine holds a WebGL context, and browsers allow few. The one left longest ago makes room.
const MOST = 4;
let awake = [];

let drawable;
function canDraw() {
  if (drawable === undefined) {
    let gl = null;
    try { gl = document.createElement('canvas').getContext('webgl2'); } catch {}
    drawable = !!gl && 'DecompressionStream' in window;
    gl?.getExtension('WEBGL_lose_context')?.loseContext();
  }
  return drawable;
}

// The voice alone, with the calls of the engine, for browsers that cannot draw the scene.
function voice(src, D) {
  const audio = new Audio(`${src}audio.mp3`);
  audio.preload = 'metadata';
  let at = 0, started = false, error = null, say = () => {};
  const now = () => (audio.readyState ? audio.currentTime : at);
  audio.onloadedmetadata = () => { if (at) audio.currentTime = at; };
  for (const k of ['timeupdate', 'play', 'pause', 'seeked', 'ended']) audio.addEventListener(k, () => say());
  audio.onerror = () => { error = audio.error; say(); };
  return {
    audio, canvas: null,
    get time() { return now(); },
    get playing() { return !audio.paused; },
    get started() { return started; },
    get ended() { return started && audio.paused && now() >= D - 0.05; },
    get error() { return error; },
    load() {}, destroy() {}, thumb() {}, copy() {}, redraw() {},
    settled: (a, b) => ({ first: a, last: b - 0.05 }),
    onChange(f) { say = f; },
    seek(v) { started = true; at = v; if (audio.readyState) audio.currentTime = v; say(); },
    play() { if (now() >= D - 0.05) this.seek(0); started = true; return audio.play().catch(() => say()); },
    pause() { audio.pause(); say(); },
    setRate(r) { audio.defaultPlaybackRate = audio.playbackRate = r; },
    setMuted(m) { audio.muted = m; },
  };
}

// `beside` is the player this one copies, when it is kept in view beside a proof. `claim` stops any other player.
export function film(fig, raw, beside, claim) {
  const $ = (s) => fig.querySelector(s);
  const D = raw.duration, chapters = raw.chapters, src = BASE + raw.src;
  const stage = $('.stage'), view = $('.view'), idle = $('.idle'), band = $('.subs'), cues = [...band.querySelectorAll('p')];
  const play = $('.play'), time = $('.time > span'), cc = $('.cc'), keep = $('.keep'), track = $('.scrub');
  const audio = $('.audio'), sound = $('.sound'), volume = $('.volume');
  // A copy made for the pin starts clean.
  view.replaceChildren();
  fig.classList.remove('filled', 'blind');
  $('.now-list')?.replaceChildren();
  for (const m of fig.querySelectorAll('.menu')) m.hidden = true;
  for (const b of fig.querySelectorAll('[aria-expanded]')) b.setAttribute('aria-expanded', false);
  audio.classList.remove('open');
  track.classList.remove('held');
  for (const b of fig.querySelectorAll('.quiet')) b.classList.remove('quiet');

  let engine = null, loading = null, scrub = null, clip = null, ghost = null, carry = false;
  let t = 0, started = false, rate = 1, held = false, cue = -1, shown = '', seen = false, failed = false;
  const running = () => held || !!engine?.playing;
  const end = () => (clip ? clip.to : D);
  const over = () => (clip ? t >= clip.to - 0.05 : !!engine?.ended || (started && t >= D - 0.05));
  const isFull = () => document.fullscreenElement === fig || fig.classList.contains('filled');
  const me = { audio, hide: () => hide(), show: () => showChoices(), rest: () => rest(), get idle() { return !seen && !running() && !isFull(); } };
  const api = { raw, pace: 1 };

  function sync() {
    const i = started ? raw.cues.findIndex(([a, b]) => t >= a && t < b) : -1;
    if (i !== cue) { cues[cue]?.classList.remove('on'); cues[i]?.classList.add('on'); cue = i; }
    scrub?.(t);
    const label = clock(t);
    if (time.textContent !== label) time.textContent = label;
    const mode = running() ? 'pause' : over() ? 'replay' : 'play';
    if (mode !== shown) {
      shown = mode;
      const name = mode[0].toUpperCase() + mode.slice(1);
      play.dataset.is = mode;
      play.setAttribute('aria-label', name);
      play.dataset.tip = `${name} (k)`;
    }
  }
  function follow() {
    if (!engine) return;
    if (engine.error) return fail();
    t = Math.min(D, engine.time);
    started ||= engine.started;
    if (clip && running() && t >= clip.to) { t = clip.to; engine.pause(); engine.seek(t); return; }
    sync();
  }
  function fail() {
    failed = true;
    idle.textContent = 'The explainer did not load. Reload the page to try again.';
    fig.classList.add('blind');
    view.replaceChildren();
    for (const c of fig.querySelectorAll('.controls button')) c.disabled = true;
  }

  function load() {
    loading ||= (canDraw() ? import(/* @vite-ignore */ BASE + raw.engine).then((m) => m.createEngine(view, src)) : Promise.resolve(voice(src, D)))
      .then(async (e) => {
        await e.load();
        engine = fig.engine = e;
        e.setRate(rate);
        showChoices();
        e.onChange(follow);
        if (e.canvas) {
          idle.textContent = '';
          awake.push(me);
          for (const p of awake.filter((p) => p.idle).slice(0, Math.max(0, awake.length - MOST))) p.rest();
        } else {
          idle.textContent = 'This browser cannot draw the animation, so only the narration plays.';
          fig.classList.add('blind');
        }
        if (started) e.seek(t);
        scrub ||= bar();
        sync();
        return e;
      }).catch((x) => { console.error(x); loading = null; fail(); });
    return loading;
  }
  // Let go of the engine and keep the viewer's place.
  function rest() {
    const gl = engine.canvas?.getContext('webgl2');
    engine.destroy();
    gl?.getExtension('WEBGL_lose_context')?.loseContext();
    view.replaceChildren();
    engine = fig.engine = loading = null;
    awake = awake.filter((p) => p !== me);
  }
  const act = (f) => { if (failed) return; if (engine) f(engine); else load().then((e) => e && (!beside || seen) && f(e)); };

  function seekTo(v) { t = Math.min(D, Math.max(0, v)); started = true; act((e) => e.seek(t)); sync(); }
  function stop() { held = false; engine?.pause(); sync(); }
  function start() {
    claim(stop);
    if (clip && over()) seekTo(clip.from);
    started = true;
    act((e) => e.play());
  }
  const flip = () => (running() ? stop() : start());
  const seek = (v) => { clip = null; seekTo(v); };

  function bar() {
    // Moments at which each chapter holds still are kept, so they outlive a rested engine.
    const still = chapters.map((c, i) => engine.settled(c.time, chapters[i + 1]?.time ?? D));
    if (!still.length) still.push(engine.settled(0, D));
    for (const c of [play, speed.btn, cc, views.btn]) c.disabled = false;
    return createScrubber(fig, {
      duration: D,
      scene: { settled: (a) => still[Math.max(0, chapters.findIndex((c) => c.time === a))] },
      thumb: (c) => ({ draw: (v) => engine?.thumb(c, v) }),
    }, chapters, { clock, pace: 1, toggle: flip, seek, jump: (v) => { seek(v); start(); } });
  }

  play.addEventListener('click', flip);
  stage.addEventListener('click', flip);
  // A tooltip goes away once its button is pressed.
  $('.controls').addEventListener('pointerdown', (e) => {
    const b = e.target.closest('.btn');
    b?.classList.add('quiet');
    b?.addEventListener('pointerleave', () => b.classList.remove('quiet'), { once: true });
  });
  // The voice waits while the bar is dragged.
  track.addEventListener('gotpointercapture', () => {
    track.classList.add('held');
    if (engine?.playing) { held = true; engine.pause(); }
  });
  track.addEventListener('lostpointercapture', () => {
    track.classList.remove('held');
    if (!held) return;
    held = false;
    if (over()) sync(); else start();
  });

  // ---------- Sound and captions ----------
  function showChoices() {
    const heard = soundOn && level > 0;
    sound.setAttribute('aria-pressed', heard);
    audio.classList.toggle('on', soundOn);
    volume.value = level;
    volume.setAttribute('aria-valuetext', `${level}%`);
    volume.style.setProperty('--done', `${level}%`);
    if (engine) { engine.setMuted(!heard); engine.audio.volume = (level / 100) ** 2; }
    cc.setAttribute('aria-pressed', captions);
    fig.classList.toggle('captioned', captions);
    fit();
  }
  // Captions sit inside the stage and the picture makes room above them, so nothing around the stage moves.
  function fit() {
    const W = stage.clientWidth, H = stage.clientHeight;
    if (!W || !H) return;
    const h = Math.min(H, (W * 9) / 16), room = captions ? band.offsetHeight : 0;
    const k = Math.min(1, (H - room) / h), top = (H - room - h * k) / 2;
    stage.style.setProperty('--fit', `translateY(${top + (h * k - H) / 2}px) scale(${k})`);
    band.style.bottom = `${top}px`;
  }
  const sizes = new ResizeObserver(fit);
  sizes.observe(stage);
  sizes.observe(band);
  const toggleSound = () => { soundOn = !soundOn || !level; if (soundOn && !level) level = 80; tell(); };
  const toggleCaptions = () => { captions = !captions; tell(); };
  // The slider shows on hover or focus, and for a moment after a tap so touch screens find it.
  let linger, hover = false, touched = false;
  const hide = () => { clearTimeout(linger); audio.classList.remove('open'); };
  const reveal = () => { audio.classList.add('open'); clearTimeout(linger); if (!hover) linger = setTimeout(hide, 3000); };
  audio.addEventListener('pointerdown', (e) => { touched = e.pointerType !== 'mouse'; });
  audio.addEventListener('pointerenter', (e) => { if (e.pointerType === 'mouse') { hover = true; reveal(); } });
  audio.addEventListener('pointerleave', (e) => { if (e.pointerType === 'mouse') { hover = false; hide(); } });
  const hold = () => { clearTimeout(linger); audio.classList.add('open'); };
  audio.addEventListener('focusin', (e) => { if (e.target.matches(':focus-visible')) hold(); });
  audio.addEventListener('keyup', (e) => { if (e.target.matches(':focus-visible')) hold(); });
  audio.addEventListener('focusout', (e) => { if (!hover && !audio.contains(e.relatedTarget)) hide(); });
  sound.addEventListener('click', () => { toggleSound(); if (soundOn && touched) reveal(); });
  volume.addEventListener('input', () => { level = Number(volume.value); tell(); if (touched) reveal(); });
  cc.addEventListener('click', toggleCaptions);
  players.push(me);
  showChoices();

  // ---------- Menus ----------
  let opened = null;
  const outside = (e) => {
    if (!opened || opened.box.contains(e.target)) return;
    close();
    // The press that dismisses a menu should not also pause the explainer under it.
    if (stage.contains(e.target)) {
      const eat = (c) => c.stopImmediatePropagation();
      stage.addEventListener('click', eat, { capture: true, once: true });
      setTimeout(() => stage.removeEventListener('click', eat, true), 500);
    }
  };
  const escape = (e) => { if (e.key === 'Escape') { e.preventDefault(); close(true); } };
  function close(focus) {
    if (!opened) return;
    const { btn, list } = opened;
    opened = null;
    list.hidden = true;
    btn.setAttribute('aria-expanded', false);
    document.removeEventListener('pointerdown', outside, true);
    document.removeEventListener('keydown', escape, true);
    if (focus) btn.focus({ preventScroll: true });
  }
  function menu(box, now, choose, direct) {
    const btn = box.querySelector('.btn'), list = box.querySelector('.menu'), all = [...list.querySelectorAll('button')];
    const rows = () => all.filter((b) => !b.hidden);
    const mark = () => { const v = String(now()); for (const b of all) b.setAttribute('aria-checked', b.dataset.v === v); };
    btn.addEventListener('click', (e) => {
      if (opened?.box === box) return close();
      close();
      scrub?.close();
      if (direct?.()) return;
      mark();
      opened = { box, btn, list };
      list.hidden = false;
      list.classList.remove('below');
      list.style.maxHeight = '';
      const r = list.getBoundingClientRect(), up = r.bottom - 8, down = innerHeight - btn.getBoundingClientRect().bottom - 16;
      if (r.height > up && down > up) { list.classList.add('below'); list.style.maxHeight = `${down}px`; } else if (r.height > up) list.style.maxHeight = `${up}px`;
      btn.setAttribute('aria-expanded', true);
      document.addEventListener('pointerdown', outside, true);
      document.addEventListener('keydown', escape, true);
      if (e.detail === 0) (rows().find((b) => b.ariaChecked === 'true') || rows()[0]).focus({ preventScroll: true });
    });
    list.addEventListener('click', (e) => {
      const b = e.target.closest('button');
      if (!b) return;
      close(e.detail === 0);
      choose(b.dataset.v, e.detail === 0);
    });
    box.addEventListener('keydown', (e) => {
      const d = { ArrowDown: 1, ArrowUp: -1 }[e.key];
      if (list.hidden || !d) return;
      e.preventDefault();
      const r = rows(), k = r.indexOf(document.activeElement);
      r[(k < 0 ? (d > 0 ? 0 : r.length - 1) : (k + d + r.length) % r.length)].focus();
    });
    box.addEventListener('focusout', (e) => { if (e.relatedTarget && !box.contains(e.relatedTarget)) close(); });
    return { btn, all, mark };
  }

  const speed = menu($('.rate'), () => rate, (v) => setRate(Number(v)));
  function setRate(r) {
    rate = r;
    engine?.setRate(r);
    const label = r === 1 ? 'Playback speed' : `Playback speed ${r}×`;
    speed.btn.setAttribute('aria-label', label);
    speed.btn.dataset.tip = label;
    speed.btn.style.setProperty('--turn', `${(r - 1) * 80}deg`);
    speed.btn.classList.toggle('changed', r !== 1);
    $('.badge').textContent = r === 1 ? '' : `${r}×`;
  }
  setRate(1);

  // ---------- Views: in the page, pinned, side by side, full screen ----------
  const home = beside || api;
  const pinnable = () => !!beside || (!!keep && roomy.matches);
  const docked = () => (home.pin?.on() ? (home.pin.mode() === 'split' ? 'split' : 'float') : 'page');
  const current = () => (isFull() ? 'full' : docked());
  async function enter() {
    if (isFull()) return;
    if (document.fullscreenEnabled) await fig.requestFullscreen().catch(() => fig.classList.add('filled'));
    else fig.classList.add('filled');
    resized();
  }
  async function leave() {
    if (!isFull()) return;
    if (document.fullscreenElement === fig) await document.exitFullscreen().catch(() => {});
    fig.classList.remove('filled');
    resized();
  }
  let wasFull = false;
  function resized() {
    const on = isFull();
    if (on === wasFull) return;
    wasFull = on;
    close();
    scrub?.close();
    showView();
    engine?.redraw();
    if (!on && beside) dispatchEvent(new Event('resize'));
  }
  document.addEventListener('fullscreenchange', resized);
  const toggleFull = () => (isFull() ? leave() : enter());

  async function choose(v, keys) {
    const was = current();
    if (v === was) return;
    if (v === 'full') return enter();
    await leave();
    const { pin } = home;
    if (!pin) return;
    if (v === 'page') {
      if (!pin.on()) return;
      const back = pin.side().state();
      home.press();
      return home.give(back, keys);
    }
    if (pin.on()) pin.split(v === 'split');
    else { home.split = v === 'split'; home.press(); }
    home.showView();
    if (keys) pin.side()?.focus();
  }
  const views = menu($('.views'), current, choose, () => { if (pinnable()) { showView(); return false; } toggleFull(); return true; });
  function showView() {
    const v = current(), many = pinnable(), b = views.btn;
    b.dataset.is = v;
    const label = many ? 'View' : v === 'full' ? 'Exit full screen' : 'Full screen';
    b.setAttribute('aria-label', label);
    b.dataset.tip = many ? label : `${label} (f)`;
    if (many) { b.setAttribute('aria-haspopup', 'menu'); b.setAttribute('aria-expanded', opened?.btn === b); } else { b.removeAttribute('aria-haspopup'); b.removeAttribute('aria-expanded'); }
    // A wide window has room in its margin, so there is nothing to put side by side.
    for (const x of views.all) if (x.dataset.v === 'split') x.hidden = !!home.pin?.wide();
  }
  roomy.addEventListener('change', showView);
  showView();

  const partAt = () => chapters.reduce((cur, c, i) => (t + 0.02 >= c.time ? i : cur), 0);
  const back = () => { const i = partAt(); seek(chapters[t - (chapters[i]?.time ?? 0) > 2 ? i : Math.max(0, i - 1)]?.time ?? 0); };
  const ahead = () => { const c = chapters[Math.min(chapters.length - 1, partAt() + 1)]; if (c) seek(c.time); };
  fig.addEventListener('keydown', (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.defaultPrevented) return;
    if (e.key === 'Escape' && fig.classList.contains('filled')) return leave();
    const key = { c: toggleCaptions, k: flip, m: toggleSound, f: toggleFull, '[': back, ']': ahead }[e.key.toLowerCase()];
    if (key) { e.preventDefault(); key(); }
  });

  if (!beside) {
    load();
    new IntersectionObserver(([e]) => {
      seen = e.isIntersecting;
      if (seen) load();
      else if (awake.includes(me)) awake = awake.filter((p) => p !== me).concat(me);
    }, { rootMargin: '600px' }).observe(fig);
    new IntersectionObserver(([e]) => { if (e.isIntersecting || isFull()) return; if (running()) stop(); scrub?.close(); close(); }).observe(fig);
  } else {
    const dock = fig.parentNode;
    new MutationObserver(() => { engine?.redraw(); showView(); home.showView(); }).observe(dock, { attributes: true, attributeFilter: ['data-mode'] });
  }

  // ---------- One scene at a time, beside a proof ----------
  function show(a, b) {
    // Whoever pins an explainer while watching it goes on watching until they move to another passage.
    if (carry) { carry = false; return; }
    act((e) => {
      const still = e.settled(a, b).last, said = Math.max(a, ...raw.spoken.filter((s) => s > a && s <= b + 0.05));
      const to = Math.min(Math.max(still, said + 0.1), b - 0.05, D);
      if (started && e.canvas && !calm.matches) {
        if (!ghost) {
          ghost = stage.insertBefore(document.createElement('canvas'), band);
          ghost.className = 'ghost';
          ghost.setAttribute('aria-hidden', 'true');
        }
        e.copy(ghost);
        for (const x of ghost.getAnimations()) x.cancel();
        ghost.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 350, easing: 'ease-out' });
      }
      clip = { from: a, to: Math.max(a + 0.1, to) };
      if (calm.matches) { stop(); seekTo(clip.to); return; }
      seekTo(a);
      start();
    });
  }
  // Called on the copy just before it is shown.
  function take(from) {
    const was = from.state();
    clip = null; seen = true; carry = was.running;
    setRate(was.rate);
    if (was.started) seekTo(was.t);
    if (was.running || !raw.marked) start();
    else act(() => {});
  }
  // Called on the player in the page when the viewer leaves the pin.
  function give(was, keys) {
    showView();
    setRate(was.rate);
    if (was.started) seekTo(was.t);
    const r = fig.getBoundingClientRect();
    if (r.top < 0 || r.bottom > innerHeight) fig.scrollIntoView({ block: 'center', behavior: 'instant' });
    if (was.running) start();
    if (keys) views.btn.focus({ preventScroll: true });
  }
  return Object.assign(api, {
    show, take, give, showView, full: isFull,
    press: () => keep.click(),
    focus: () => views.btn.focus({ preventScroll: true }),
    state: () => ({ t, started, rate, running: running() }),
    stop: () => { stop(); scrub?.close(); close(); if (beside) { seen = false; carry = false; leave(); } },
  });
}
