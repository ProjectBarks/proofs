// The controls of one narrated explainer. The engine, built from manim-web, draws the scene live and plays the
// voice. The progress bar, the chapter list and the pin are the gallery's own.
import { ICON } from './markup.js';
import { createScrubber } from './scrubber.js';

const SPEEDS = [1, 1.25, 1.5, 2, 0.75];
const BASE = import.meta.url.replace(/[^/]*$/, '');
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const calm = matchMedia('(prefers-reduced-motion: reduce)');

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
  const play = $('.play'), time = $('.time > span'), speed = $('.speed'), cc = $('.cc'), full = $('.full');
  const audio = $('.audio'), sound = $('.sound'), volume = $('.volume');
  // A copy made for the pin starts clean.
  view.replaceChildren();
  fig.classList.remove('filled', 'blind');
  $('.now-list')?.replaceChildren();

  let engine = null, loading = null, scrub = null, clip = null, ghost = null, carry = false;
  let t = 0, started = false, rate = 0, cue = -1, shown = '', seen = false, failed = false;
  const running = () => !!engine?.playing;
  const end = () => (clip ? clip.to : D);
  const over = () => (clip ? t >= clip.to - 0.05 : !!engine?.ended || (started && t >= D - 0.05));
  const isFull = () => document.fullscreenElement === fig || fig.classList.contains('filled');
  const me = { audio, hide: () => hide(), show: () => showChoices(), rest: () => rest(), get idle() { return !seen && !running() && !isFull(); } };

  function sync() {
    const i = started ? raw.cues.findIndex(([a, b]) => t >= a && t < b) : -1;
    if (i !== cue) { cues[cue]?.classList.remove('on'); cues[i]?.classList.add('on'); cue = i; }
    scrub?.(t);
    const label = clock(t);
    if (time.textContent !== label) time.textContent = label;
    const mode = running() ? 'pause' : over() ? 'replay' : 'play';
    if (mode !== shown) {
      shown = mode;
      play.innerHTML = ICON[mode];
      play.setAttribute('aria-label', mode[0].toUpperCase() + mode.slice(1));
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
        e.setRate(SPEEDS[rate]);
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
  function stop() { engine?.pause(); sync(); }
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
    for (const c of [play, speed, cc, full]) c.disabled = false;
    return createScrubber(fig, {
      duration: D,
      scene: { settled: (a) => still[Math.max(0, chapters.findIndex((c) => c.time === a))] },
      thumb: (c) => ({ draw: (v) => engine?.thumb(c, v) }),
      // The preview may reach past the ends of a bar that shares its row with the controls.
      room: (b, w) => { const r = b.getBoundingClientRect(), f = fig.getBoundingClientRect(); return [f.left - r.left, f.right - r.left - w]; },
    }, chapters, { clock, pace: 1, toggle: flip, seek, jump: (v) => { seek(v); start(); } });
  }

  play.addEventListener('click', flip);
  stage.addEventListener('click', flip);

  // ---------- Sound and captions ----------
  function showChoices() {
    const heard = soundOn && level > 0;
    sound.innerHTML = ICON[heard ? 'on' : 'off'];
    sound.setAttribute('aria-pressed', heard);
    sound.title = heard ? 'Turn sound off' : 'Turn sound on';
    audio.classList.toggle('on', soundOn);
    volume.value = level;
    volume.setAttribute('aria-valuetext', `${level}%`);
    volume.style.setProperty('--done', `${level}%`);
    if (engine) { engine.setMuted(!heard); engine.audio.volume = (level / 100) ** 2; }
    cc.setAttribute('aria-pressed', captions);
    cc.title = captions ? 'Turn captions off' : 'Turn captions on';
    band.classList.toggle('open', captions);
  }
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

  const setRate = (r) => { rate = r; engine?.setRate(SPEEDS[rate]); speed.textContent = `${SPEEDS[rate]}×`; };
  setRate(0);
  speed.addEventListener('click', () => setRate((rate + 1) % SPEEDS.length));

  const toggleFull = () => {
    if (beside) return;
    if (document.fullscreenElement) document.exitFullscreen().catch(() => {});
    else if (fig.classList.contains('filled')) fig.classList.remove('filled');
    else if (document.fullscreenEnabled) fig.requestFullscreen().catch(() => fig.classList.add('filled'));
    else fig.classList.add('filled');
  };
  full.addEventListener('click', toggleFull);

  const partAt = () => chapters.reduce((cur, c, i) => (t + 0.02 >= c.time ? i : cur), 0);
  const back = () => { const i = partAt(); seek(chapters[t - (chapters[i]?.time ?? 0) > 2 ? i : Math.max(0, i - 1)]?.time ?? 0); };
  const ahead = () => { const c = chapters[Math.min(chapters.length - 1, partAt() + 1)]; if (c) seek(c.time); };
  fig.addEventListener('keydown', (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.defaultPrevented) return;
    if (e.key === 'Escape' && fig.classList.contains('filled')) return toggleFull();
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
    new IntersectionObserver(([e]) => { if (e.isIntersecting || isFull()) return; if (running()) stop(); scrub?.close(); }).observe(fig);
  } else {
    const dock = fig.parentNode;
    new MutationObserver(() => engine?.redraw()).observe(dock, { attributes: true, attributeFilter: ['data-mode'] });
    // A floating panel that grows with its captions stays on screen.
    new ResizeObserver(() => {
      if (dock.dataset.mode !== 'floating' || dock.hidden) return;
      const most = innerHeight - dock.offsetHeight - 8;
      if (dock.offsetTop > most) dock.style.top = `${Math.max(8, most)}px`;
    }).observe(fig);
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
          ghost = stage.appendChild(document.createElement('canvas'));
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
  return {
    raw, pace: 1, show, take,
    state: () => ({ t, started, rate, running: running() }),
    stop: () => { stop(); scrub?.close(); if (beside) { seen = false; carry = false; } },
  };
}
