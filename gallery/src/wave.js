// Stretches the ticks of the side navigator along a bell curve that glides after the pointer.
// Positions are measured in ticks, so 2.5 lies halfway between the third and fourth tick.

// Resting sizes match .ticks in style.css. The peak of the curve is half as large again.
const REST = 10, CURRENT = 16, GROW = 0.5, SPREAD = 44;

export function createWave(ticks) {
  const calm = matchMedia('(prefers-reduced-motion: reduce)');
  let at = 0, goal = 0, speed = 0, amp = 0, want = 0, raf = 0, last = 0, pitch = 14, top = 0, most = 0;

  function measure() {
    const all = ticks.children;
    if (all.length < 2) return;
    const a = all[0].getBoundingClientRect(), z = all[all.length - 1].getBoundingClientRect();
    pitch = (z.top - a.top) / (all.length - 1);
    top = a.top + a.height / 2;
    most = document.documentElement.clientWidth * 0.1;
  }

  function draw() {
    const all = ticks.children, spread = Math.max(SPREAD / pitch, 2.2);
    for (let i = 0; i < all.length; i++) {
      const t = all[i], on = t.hasAttribute('aria-current');
      if (!amp) { t.removeAttribute('style'); continue; }
      const d = (i - at) / spread, g = Math.exp(-d * d / 2) * amp, rest = on ? CURRENT : REST;
      const k = 1 + GROW * g, h = Math.min(on ? 3 : 2, pitch * 0.7 / (1 + GROW));
      t.style.setProperty('--w', `${Math.min(most, rest * k).toFixed(2)}px`);
      t.style.setProperty('--h', `${(h * k).toFixed(2)}px`);
      if (!on) t.style.setProperty('--c', `hsl(40 8% ${Math.round(41 + 57 * g)}%)`);
    }
  }

  function frame(now) {
    const dt = Math.min(0.05, Math.max(0, (now - last) / 1000));
    last = now;
    if (calm.matches) { at = goal; amp = want; speed = 0; } else {
      // A critically damped spring carries the peak, so it glides without overshooting.
      const k = 22, n = Math.ceil(dt / 0.008) || 1, h = dt / n;
      for (let i = 0; i < n; i++) { speed += (k * k * (goal - at) - 2 * k * speed) * h; at += speed * h; }
      amp += (want - amp) * (1 - Math.exp(-dt * (want ? 14 : 11)));
    }
    const done = Math.abs(goal - at) * pitch < 0.1 && Math.abs(speed) * pitch < 2 && Math.abs(want - amp) < 0.004;
    if (done) { at = goal; amp = want; speed = 0; }
    draw();
    raf = done ? 0 : requestAnimationFrame(frame);
  }
  const run = () => { if (!raf) { last = performance.now(); raf = requestAnimationFrame(frame); } };

  return {
    measure,
    // The tick position under a height on screen.
    under: (y) => Math.max(0, Math.min(ticks.children.length - 1, (y - top) / pitch)),
    to(i) {
      goal = i;
      if (amp < 0.05) { at = i; speed = 0; }
      want = 1;
      run();
    },
    rest() { want = 0; if (amp) run(); },
    redraw() { if (amp) draw(); },
    clear() { cancelAnimationFrame(raf); raf = 0; amp = want = speed = 0; },
  };
}
