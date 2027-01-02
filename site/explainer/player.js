// The controls of each narrated explainer in the gallery. explainer-3d.js, built from manim-web, draws the scene
// and plays the voice. It is fetched once an explainer comes near. Captions come from the explainer's WebVTT
// file and show in the band under the picture.

const SPEEDS = [1, 1.25, 1.5, 2, 0.75];
const HOLD = 0.6; // seconds a caption stays through a short pause, so the band does not flicker
const icon = (d) => `<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">${d}</svg>`;
const stroke = (d, w = 1.6) => `<path d="${d}" fill="none" stroke="currentColor" stroke-width="${w}" stroke-linecap="round" stroke-linejoin="round"/>`;
const horn = '<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/>';
const ICON = {
  play: icon('<path d="M6 3.5v13l11-6.5z" fill="currentColor"/>'),
  pause: icon('<path d="M5 4h3.5v12H5zM11.5 4H15v12h-3.5z" fill="currentColor"/>'),
  replay: icon(stroke('M4 10a6 6 0 1 0 2-4.5M4 3v3.5h3.5', 1.8)),
  on: icon(horn + stroke('M13.5 7.2a4 4 0 0 1 0 5.6M16 4.8a7.4 7.4 0 0 1 0 10.4')),
  off: icon(horn + stroke('M13.5 7.5l5 5m0-5l-5 5')),
};
const clamp = (v, hi = 1) => Math.min(hi, Math.max(0, v));
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const seconds = (t) => t.split(':').reduce((s, x) => s * 60 + Number(x), 0);
const decode = (s) => s.replace(/<[^>]*>/g, '').replace(/&(amp|lt|gt|quot|#39|nbsp);/g, (_, c) => ({ amp: '&', lt: '<', gt: '>', quot: '"', '#39': "'", nbsp: ' ' })[c]);
const cues = (vtt) => vtt.replace(/\r/g, '').split(/\n{2,}/).flatMap((b) => {
  const m = b.match(/^(?:[^\n]*\n)?([\d:.]+)\s+-->\s+([\d:.]+)[^\n]*\n([\s\S]+)/);
  return m && !b.startsWith('NOTE') ? [{ from: seconds(m[1]), to: seconds(m[2]), text: decode(m[3].trim()) }] : [];
});

// One choice of captions for every explainer on the page.
let captions = true;
const players = [];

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
  let at = 0, started = false, error = null, tell = () => {};
  const now = () => (audio.readyState ? audio.currentTime : at);
  audio.onloadedmetadata = () => { if (at) audio.currentTime = at; };
  for (const k of ['timeupdate', 'play', 'pause', 'seeked', 'ended']) audio.addEventListener(k, () => tell());
  audio.onerror = () => { error = audio.error; tell(); };
  return {
    audio, ready: true, canvas: null, duration: D,
    get time() { return now(); },
    get playing() { return !audio.paused; },
    get started() { return started; },
    get ended() { return started && audio.paused && now() >= D - 0.05; },
    get error() { return error; },
    load() {}, destroy() {},
    onChange(f) { tell = f; },
    seek(v) { started = true; at = v; if (audio.readyState) audio.currentTime = v; tell(); },
    play() {
      for (const p of players) if (p.engine !== this) p.pause();
      if (now() >= D - 0.05) this.seek(0);
      started = true;
      return audio.play().catch(() => tell());
    },
    pause() { audio.pause(); },
    setRate(r) { audio.defaultPlaybackRate = audio.playbackRate = r; },
    setMuted(m) { audio.muted = m; },
  };
}
const motor = (el, src, D) => (canDraw() ? import('./explainer-3d.js').then((m) => m.createEngine(el, src)) : Promise.resolve(voice(src, D)));

function player(film) {
  const $ = (s) => film.querySelector(s);
  const screen = $('.screen'), [poster, view] = screen.children, band = $('.subs'), idle = $('.subs-idle'), big = $('.big');
  const bar = $('.scrub'), knob = $('.knob'), peek = $('.peek'), [peekTime, peekName] = peek.firstChild.children;
  const play = $('.play'), sound = $('.sound'), time = $('.time'), now = $('.now'), nowBtn = $('.now-name'), list = $('.now-list');
  const cc = $('.cc'), speed = $('.speed'), full = $('.full');
  const D = Number(film.dataset.length);
  const rows = list ? [...list.children] : [];
  const parts = [...$('.segs').children].map((el, i, all) => {
    const at = Number(el.dataset.at), [ahead, done] = el.querySelectorAll('i');
    return { el, at, len: (all[i + 1] ? Number(all[i + 1].dataset.at) : D) - at, ahead, done, title: rows[i]?.firstChild.textContent || '' };
  });
  const partAt = (t) => parts.reduce((cur, c, i) => (t + 0.05 >= c.at ? i : cur), 0);
  const share = (c, t) => `scaleX(${clamp((t - c.at) / c.len)})`;

  let drag = false, lines = [], loading = null, engine = null, cue = null, failed = false, muted = false, t = 0, mode = 'play', part = -1, said = '', rate = 0, kept = null, seen = false;
  const me = { showCaptions, pause: () => pause(), get engine() { return engine; }, get idle() { return !!engine && !seen && !engine.playing && !isFull(); }, rest };

  function load() {
    loading ||= Promise.all([motor(view, film.dataset.src, D), lines.length ? '' : fetch(`${film.dataset.src}captions.vtt`).then((r) => { if (!r.ok) throw new Error(r.status); return r.text(); })])
      .then(([e, vtt]) => {
        if (vtt) lines = cues(vtt).map((c, i, all) => {
          const el = document.createElement('p');
          el.textContent = c.text;
          band.append(el);
          const next = all[i + 1]?.from ?? Infinity;
          return { ...c, to: next - c.to < HOLD ? next : c.to, el };
        });
        engine = film.engine = e;
        e.setMuted(muted);
        e.setRate(SPEEDS[rate]);
        e.onChange(follow);
        if (canDraw()) {
          awake.push(me);
          for (const p of awake.filter((p) => p.idle).slice(0, Math.max(0, awake.length - MOST))) p.rest();
        }
        if (kept !== null) e.seek(kept);
        e.load();
        follow();
        return e;
      }).catch(() => { loading = null; fail(); });
    return loading;
  }
  // Let go of the engine and keep the viewer's place.
  function rest() {
    kept = engine.started ? engine.time : null;
    const gl = engine.canvas?.getContext('webgl2');
    engine.destroy();
    gl?.getExtension('WEBGL_lose_context')?.loseContext();
    view.replaceChildren();
    engine = film.engine = loading = null;
    poster.hidden = false;
    awake = awake.filter((p) => p !== me);
    draw();
  }
  const act = (f) => (engine ? f(engine) : load().then((e) => e && f(e)));

  function caption() {
    const next = failed || !engine?.started ? idle : captions ? lines.find((c) => t >= c.from && t < c.to)?.el : null;
    if (next === cue) return;
    cue?.classList.remove('on');
    next?.classList.add('on');
    cue = next;
  }
  cue = idle;

  function draw() {
    caption();
    for (const c of parts) c.done.style.transform = share(c, t);
    knob.style.left = `${(t / D) * 100}%`;
    const i = partAt(t), label = `${clock(t)} / ${clock(D)}`;
    if (label !== said || i !== part) {
      said = time.textContent = label;
      bar.setAttribute('aria-valuenow', t.toFixed(1));
      bar.setAttribute('aria-valuetext', `${clock(t)} of ${clock(D)}${parts[i].title ? `, ${parts[i].title}` : ''}`);
    }
    if (i !== part) {
      part = i;
      if (nowBtn) {
        nowBtn.firstChild.textContent = parts[i].title;
        nowBtn.setAttribute('aria-label', `Chapter: ${parts[i].title}. Show all chapters`);
        rows.forEach((b, k) => (k === i ? b.setAttribute('aria-current', 'true') : b.removeAttribute('aria-current')));
      }
    }
    const m = engine?.playing ? 'pause' : engine?.ended ? 'replay' : 'play';
    if (m !== mode) {
      mode = m;
      play.innerHTML = ICON[m];
      play.setAttribute('aria-label', m[0].toUpperCase() + m.slice(1));
    }
  }
  function follow() {
    if (engine.error) return fail();
    poster.hidden = !!engine.canvas;
    if (!canDraw() && !screen.querySelector('.blind')) {
      const blind = screen.appendChild(document.createElement('p'));
      blind.className = 'blind';
      blind.textContent = 'This browser cannot draw the animation, so only the narration plays.';
    }
    if (!drag) t = clamp(engine.time, D);
    draw();
  }

  function fail() {
    failed = true;
    idle.textContent = 'The explainer did not load. Reload the page to try again.';
    draw();
  }
  function start() {
    if (failed) return;
    if (document.activeElement === big) play.focus({ preventScroll: true });
    act((e) => e.play());
  }
  const pause = () => engine?.pause();
  const flip = () => (engine?.playing ? pause() : start());
  function seek(v) {
    t = clamp(v, D);
    act((e) => e.seek(clamp(v, D)));
    draw();
  }
  const back = () => { const i = partAt(t); return parts[t - parts[i].at > 2 ? i : Math.max(0, i - 1)].at; };
  const ahead = () => parts[Math.min(parts.length - 1, partAt(t) + 1)].at;
  for (const el of [play, big, screen]) el.addEventListener('click', flip);

  function showCaptions() {
    cc.setAttribute('aria-pressed', captions);
    cc.title = captions ? 'Turn captions off' : 'Turn captions on';
    caption();
  }
  showCaptions();
  const toggleCaptions = () => { captions = !captions; for (const p of players) p.showCaptions(); };
  cc.addEventListener('click', toggleCaptions);

  const toggleSound = () => {
    muted = !muted;
    engine?.setMuted(muted);
    sound.innerHTML = ICON[muted ? 'off' : 'on'];
    sound.setAttribute('aria-pressed', !muted);
    sound.title = muted ? 'Turn sound on' : 'Turn sound off';
  };
  sound.addEventListener('click', toggleSound);
  speed.addEventListener('click', () => {
    rate = (rate + 1) % SPEEDS.length;
    engine?.setRate(SPEEDS[rate]);
    speed.textContent = `${SPEEDS[rate]}×`;
  });
  const isFull = () => document.fullscreenElement === film || film.classList.contains('filled');
  const toggleFull = () => {
    if (document.fullscreenElement) document.exitFullscreen().catch(() => {});
    else if (film.classList.contains('filled')) film.classList.remove('filled');
    else if (document.fullscreenEnabled) film.requestFullscreen().catch(() => film.classList.add('filled'));
    else film.classList.add('filled');
  };
  full.addEventListener('click', toggleFull);
  film.addEventListener('keydown', (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.defaultPrevented) return;
    if (e.key === 'Escape' && film.classList.contains('filled')) return toggleFull();
    const key = { c: toggleCaptions, k: flip, m: toggleSound, f: toggleFull, '[': () => seek(back()), ']': () => seek(ahead()) }[e.key.toLowerCase()];
    if (key) { e.preventDefault(); key(); }
  });

  // ---------- Progress bar ----------
  let touch = null, over = -1;
  const point = (e) => { const r = bar.getBoundingClientRect(); return clamp((e.clientX - r.left) / r.width) * D; };
  function show(v) {
    const i = partAt(v);
    if (i !== over) { parts[over]?.el.classList.remove('over'); parts[i].el.classList.add('over'); peekName.textContent = parts[i].title; over = i; }
    peekTime.textContent = clock(v);
    for (const c of parts) c.ahead.style.transform = share(c, v);
    const W = bar.clientWidth, w = peek.offsetWidth;
    peek.style.left = `${clamp((v / D) * W - w / 2, Math.max(0, W - w))}px`;
    peek.style.bottom = `calc(100% + ${band.offsetHeight}px)`;
    bar.classList.add('peeking');
  }
  function hide() {
    parts[over]?.el.classList.remove('over');
    over = -1;
    for (const c of parts) c.ahead.style.transform = '';
    bar.classList.remove('peeking');
  }
  const move = (e) => { const v = point(e); seek(v); show(v); };
  const grab = (e) => { drag = true; touch = null; bar.setPointerCapture(e.pointerId); move(e); };
  bar.addEventListener('pointerdown', (e) => {
    if (e.button) return;
    if (e.pointerType === 'touch') touch = { x: e.clientX, y: e.clientY };
    else grab(e);
  });
  bar.addEventListener('pointermove', (e) => {
    if (drag) move(e);
    else if (touch) { const dx = Math.abs(e.clientX - touch.x); if (dx > 6 && dx > Math.abs(e.clientY - touch.y)) grab(e); }
    else if (e.pointerType !== 'touch') show(point(e));
  });
  bar.addEventListener('pointerup', (e) => {
    if (touch) { touch = null; seek(point(e)); }
    drag = false;
    if (e.pointerType === 'touch') hide();
  });
  bar.addEventListener('pointercancel', () => { drag = false; touch = null; hide(); });
  bar.addEventListener('pointerleave', () => { if (!drag) hide(); });
  bar.addEventListener('keydown', (e) => {
    if (e.key === ' ' || e.key === 'Enter') { e.preventDefault(); return flip(); }
    const to = { ArrowLeft: t - 5, ArrowRight: t + 5, ArrowDown: t - 5, ArrowUp: t + 5, PageDown: back(), PageUp: ahead(), Home: 0, End: D }[e.key];
    if (to === undefined) return;
    e.preventDefault();
    seek(to);
  });

  // ---------- Chapters ----------
  const outside = (e) => { if (!now.contains(e.target)) close(); };
  const escape = (e) => { if (e.key === 'Escape') { close(); nowBtn.focus({ preventScroll: true }); } };
  function close() {
    if (!list || list.hidden) return;
    list.hidden = true;
    nowBtn.setAttribute('aria-expanded', false);
    document.removeEventListener('pointerdown', outside, true);
    document.removeEventListener('keydown', escape);
  }
  if (nowBtn) {
    nowBtn.addEventListener('click', (e) => {
      if (!list.hidden) return close();
      hide();
      list.hidden = false;
      list.classList.remove('below');
      list.style.cssText = '';
      const row = now.getBoundingClientRect();
      list.style.setProperty('--lift', `${Math.ceil(row.top - bar.getBoundingClientRect().top) + 2}px`);
      const r = list.getBoundingClientRect(), box = film.getBoundingClientRect();
      if (r.right > box.right) list.style.left = `${parseFloat(getComputedStyle(list).left) - (r.right - box.right)}px`;
      const up = r.bottom - 8, down = innerHeight - row.bottom - 8;
      if (r.height > up && up < 200 && down > up) { list.classList.add('below'); list.style.maxHeight = `${Math.min(r.height, down)}px`; }
      else if (r.height > up) list.style.maxHeight = `${up}px`;
      nowBtn.setAttribute('aria-expanded', true);
      list.scrollTop = rows[part].offsetTop - list.clientHeight / 2;
      if (e.detail === 0) rows[part].focus({ preventScroll: true });
      document.addEventListener('pointerdown', outside, true);
      document.addEventListener('keydown', escape);
    });
    list.addEventListener('click', (e) => {
      const b = e.target.closest('button');
      if (!b) return;
      close();
      seek(Number(b.dataset.at));
      start();
      if (e.detail === 0) nowBtn.focus({ preventScroll: true });
    });
    now.addEventListener('keydown', (e) => {
      const d = { ArrowDown: 1, ArrowUp: -1 }[e.key];
      if (list.hidden || !d) return;
      e.preventDefault();
      const k = rows.indexOf(document.activeElement);
      rows[k < 0 ? part : clamp(k + d, rows.length - 1)].focus();
    });
    now.addEventListener('focusout', (e) => { if (e.relatedTarget && !now.contains(e.relatedTarget)) close(); });
  }

  // ---------- The earlier animation ----------
  const fig = film.nextElementSibling?.matches('figure[hidden]') ? film.nextElementSibling : null;
  const turn = fig?.nextElementSibling?.querySelector('button');
  turn?.addEventListener('click', () => {
    const old = fig.hidden;
    pause();
    // An animation kept in view beside the proof goes back with it.
    if (!old) fig.querySelector('.keep[aria-pressed="true"]')?.click();
    film.hidden = old;
    fig.hidden = !old;
    turn.textContent = old ? 'Back to the narrated explainer' : 'Show the earlier animation';
    (old ? fig : film).scrollIntoView({ block: 'nearest' });
  });

  new IntersectionObserver(([e]) => {
    seen = e.isIntersecting;
    if (seen) load();
    else if (engine) awake = awake.filter((p) => p !== me).concat(canDraw() ? me : []);
  }, { rootMargin: '800px' }).observe(film);
  new IntersectionObserver(([e]) => { if (!e.isIntersecting) { if (!isFull()) { pause(); close(); } } }).observe(film);
  draw();
  return me;
}

const wire = (root) => { for (const f of root.querySelectorAll?.('.film') || []) players.push(player(f)); };
wire(document);
// Entries further down the page arrive later.
new MutationObserver((all) => { for (const m of all) for (const n of m.addedNodes) if (n.nodeType === 1 && n.parentNode?.classList.contains('entry')) n.classList.contains('film') ? players.push(player(n)) : wire(n); })
  .observe(document.getElementById('app'), { childList: true, subtree: true });
