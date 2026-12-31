// The controls of one animation. Loaded with the first animation that comes near the screen.
import { ICON } from './markup.js';
import { createStage } from './player.js';
import { createScrubber } from './scrubber.js';
import { follow, hush, setSound, setVolume, soundOn, soundVolume, watchSound } from './sound.js';

const SPEEDS = [1, 1.5, 2, 0.75];
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const indexAt = (list, t) => list.reduce((cur, x, i) => (t + 0.02 >= x.time ? i : cur), -1);
let active = null;
const SCENE_PACE = 1.7; // scenes that follow the reader move faster than the narrated film
const HOLD = 0.7; // and wait at most this long between steps
const calm = matchMedia('(prefers-reduced-motion: reduce)');
const canSound = 'AudioContext' in window;
const players = [];
document.addEventListener('pointerdown', (e) => { for (const p of players) if (!p.audio.contains(e.target)) p.hide(); });

// `beside` is the player this one copies, when it is kept in view beside a proof.
export function player(fig, title, raw, PACE, beside = null) {
  const $ = (s) => fig.querySelector(s);
  const chapters = raw.chapters, lines = raw.lines || [];
  const cues = [...fig.querySelectorAll('.say > p')], idle = $('.idle'), canvas = $('.stage canvas');
  const play = $('.play'), time = $('.time'), speed = $('.speed');
  const audio = $('.audio'), sound = $('.sound'), volume = $('.volume');
  const showSound = (on) => {
    const v = soundVolume(), heard = on && v > 0;
    sound.innerHTML = ICON[heard ? 'on' : 'off'];
    sound.setAttribute('aria-pressed', heard);
    sound.title = heard ? 'Turn sound off' : 'Turn sound on';
    audio.classList.toggle('on', on);
    volume.value = v;
    volume.setAttribute('aria-valuetext', `${v}%`);
    volume.style.setProperty('--done', `${v}%`);
  };
  showSound(soundOn());
  watchSound(showSound);
  audio.hidden = !canSound;

  const stage = createStage(canvas, raw, null, beside?.scene);
  let clip = null; // the stretch of the film that matches the passage being read
  let t = 0, started = false, running = false, rate = 0, last = 0, raf = 0, cue = -2, shown = '';

  const sync = () => {
    stage.draw(started ? t : stage.poster);
    const i = started ? indexAt(lines, t) : -1;
    if (i !== cue) {
      (cues[cue] || idle).classList.remove('on');
      (cues[i] || idle).classList.add('on');
      cue = i;
    }
    scrub(t);
    const label = `${clock(t / PACE)} / ${clock(stage.duration / PACE)}`;
    if (time.textContent !== label) time.textContent = label;
    const mode = running ? 'pause' : t >= (clip ? clip.to : stage.duration) ? 'replay' : 'play';
    if (mode !== shown) {
      shown = mode;
      play.innerHTML = ICON[mode];
      play.setAttribute('aria-label', mode[0].toUpperCase() + mode.slice(1));
    }
  };
  const tick = (now) => {
    const end = clip ? clip.to : stage.duration, pace = (clip ? SCENE_PACE : PACE) * SPEEDS[rate];
    t = Math.min(end, t + (Math.min(now - last, 100) / 1000) * pace);
    last = now;
    if (clip) t = skipHold(t);
    if (t >= end) { hush(true); stop(); }
    else { follow(stage.scene, t, pace); sync(); raf = requestAnimationFrame(tick); }
  };
  const stop = () => { if (running) hush(); running = false; cancelAnimationFrame(raf); sync(); };
  const start = () => {
    if (active && active !== stop) active();
    hush();
    active = stop;
    if (clip && t >= clip.to) t = clip.from;
    else if (t >= stage.duration) t = 0;
    started = true;
    if (!running) { running = true; last = performance.now(); raf = requestAnimationFrame(tick); }
    sync();
  };
  const flip = () => (running ? stop() : start());

  play.addEventListener('click', flip);
  canvas.addEventListener('click', flip);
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
  sound.addEventListener('click', () => { setSound(!soundOn() || !soundVolume(), !running); if (soundOn() && touched) reveal(); });
  volume.addEventListener('input', () => { setVolume(Number(volume.value)); if (touched) reveal(); });
  players.push({ audio, hide });
  speed.addEventListener('click', () => { rate = (rate + 1) % SPEEDS.length; speed.textContent = `${SPEEDS[rate]}×`; });
  const scrub = createScrubber(fig, stage, chapters, {
    sections: raw.sections,
    clock, pace: PACE, toggle: flip,
    seek: (v) => { clip = null; if (running) hush(); started = true; t = v; sync(); },
    jump: (v) => { clip = null; t = v; start(); },
  });
  for (const c of [play, speed]) c.disabled = false;
  const big = document.createElement('button');
  Object.assign(big, { type: 'button', className: 'big', innerHTML: `${ICON.play}Watch the explanation` });
  big.setAttribute('aria-label', `Play animation: ${title}`);
  big.addEventListener('click', flip);
  idle.replaceChildren(big);
  sync();
  new IntersectionObserver(([e]) => { if (e.isIntersecting) return; if (running) stop(); scrub.close(); }).observe(fig);

  // ---------- One scene at a time, beside a proof ----------
  const { segments, lists, items, states } = stage.scene;
  const still = ([, , l]) => lists[l].every((id) => id >= 0);
  const clears = ([, , l]) => lists[l].every((id) => {
    if (id >= 0) return false;
    const end = states[items[-1 - id].at(-1)[1]];
    return end.fill[3] === 0 && end.stroke[3] === 0;
  });
  // Long pauses inside a scene are cut short; the last one ends the scene.
  function skipHold(v) {
    const g = clip.segs.find(([s, d]) => v * 1000 >= s && v * 1000 < s + d);
    if (!g || !still(g)) return v;
    const held = v - g[0] / 1000;
    if (g === clip.segs.at(-1)) return held > 0.3 ? clip.to : v;
    return held > HOLD ? (g[0] + g[1]) / 1000 : v;
  }
  let ghost;
  function show(a, b) {
    const all = segments.filter(([s, d]) => d > 0 && s >= a * 1000 - 20 && s < b * 1000 - 20);
    // Start after the fade that clears the previous drawing.
    let k = 0;
    while (k < all.length - 1 && clears(all[k])) k++;
    const segs = all.slice(k);
    let to = Math.min(b, stage.duration) - 0.05;
    // And end before the fade that clears this one.
    while (segs.length > 1 && clears(segs.at(-1))) to = segs.pop()[0] / 1000 - 0.05;
    if (!ghost) {
      ghost = document.createElement('canvas');
      ghost.className = 'ghost';
      ghost.setAttribute('aria-hidden', 'true');
      canvas.after(ghost);
    }
    if (started && canvas.width && !calm.matches) {
      ghost.width = canvas.width; ghost.height = canvas.height;
      ghost.getContext('2d').drawImage(canvas, 0, 0);
      for (const x of ghost.getAnimations()) x.cancel();
      ghost.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 350, easing: 'ease-out' });
    }
    clip = { from: Math.min(to, (segs.length ? segs[0][0] / 1000 : a) + 0.001), to, segs };
    if (calm.matches) { t = to; started = true; stop(); return; }
    t = clip.from;
    start();
  }
  return { scene: stage.scene, raw, pace: PACE, show, stop: () => { stop(); scrub.close(); } };
}
