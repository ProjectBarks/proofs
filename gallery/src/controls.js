// The controls of one animation. Loaded with the first animation that comes near the screen.
import { ICON } from './markup.js';
import { createStage } from './player.js';
import { createScrubber } from './scrubber.js';
import { follow, hush, setSound, setVolume, soundOn, soundVolume, watchSound } from './sound.js';

const SPEEDS = [1, 1.5, 2, 0.75];
const clock = (s) => `${Math.floor(s / 60)}:${String(Math.floor(s % 60)).padStart(2, '0')}`;
const indexAt = (list, t) => list.reduce((cur, x, i) => (t + 0.02 >= x.time ? i : cur), -1);
let active = null;
const canSound = 'AudioContext' in window;
const players = [];
document.addEventListener('pointerdown', (e) => { for (const p of players) if (!p.audio.contains(e.target)) p.hide(); });

export function player(fig, title, raw, PACE) {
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

  const stage = createStage(canvas, raw);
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
    const mode = running ? 'pause' : t >= stage.duration ? 'replay' : 'play';
    if (mode !== shown) {
      shown = mode;
      play.innerHTML = ICON[mode];
      play.setAttribute('aria-label', mode[0].toUpperCase() + mode.slice(1));
    }
  };
  const tick = (now) => {
    t = Math.min(stage.duration, t + (Math.min(now - last, 100) / 1000) * PACE * SPEEDS[rate]);
    last = now;
    if (t >= stage.duration) { hush(true); stop(); }
    else { follow(stage.scene, t, PACE * SPEEDS[rate]); sync(); raf = requestAnimationFrame(tick); }
  };
  const stop = () => { if (running) hush(); running = false; cancelAnimationFrame(raf); sync(); };
  const start = () => {
    if (active && active !== stop) active();
    hush();
    active = stop;
    if (t >= stage.duration) t = 0;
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
    seek: (v) => { if (running) hush(); started = true; t = v; sync(); },
    jump: (v) => { t = v; start(); },
  });
  for (const c of [play, speed]) c.disabled = false;
  const big = document.createElement('button');
  Object.assign(big, { type: 'button', className: 'big', innerHTML: `${ICON.play}Watch the explanation` });
  big.setAttribute('aria-label', `Play animation: ${title}`);
  big.addEventListener('click', flip);
  idle.replaceChildren(big);
  sync();
  new IntersectionObserver(([e]) => { if (e.isIntersecting) return; if (running) stop(); scrub.close(); }).observe(fig);
}
