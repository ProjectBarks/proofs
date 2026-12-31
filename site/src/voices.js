// The struck instruments, shared by the composer (to level loudness) and the synth (to play them).

export const hz = (m) => 440 * 2 ** ((m - 69) / 12);

// Each instrument is a few sine partials: [ratio, level, decay seconds]. Upper partials die first.
export const STRUCK = {
  mallet: { attack: 0.006, len: 1.6, level: 0.9, space: 0.4, parts: [[1, 1, 0.42], [2, 0.3, 0.22], [3, 0.1, 0.1], [3.98, 0.22, 0.07]] },
  keys: { attack: 0.01, len: 2.6, level: 0.75, space: 0.4, parts: [[1, 1, 0.8], [1.003, 0.35, 0.7], [2, 0.5, 0.45], [3, 0.22, 0.28], [4, 0.12, 0.16], [5, 0.05, 0.08]] },
  glass: { attack: 0.018, len: 1.8, level: 0.6, space: 0.4, parts: [[1, 1, 0.5], [2, 0.35, 0.32], [3, 0.12, 0.18]] },
  bell: { attack: 0.008, len: 2.6, level: 0.62, space: 0.7, parts: [[1, 1, 0.75], [2, 0.35, 0.5], [3, 0.14, 0.28], [4.01, 0.08, 0.15]] },
  knock: { attack: 0.004, len: 0.7, level: 0.9, space: 0.12, drop: 0.5, parts: [[1, 1, 0.13], [2, 0.35, 0.06], [3, 0.12, 0.025]] },
  bass: { attack: 0.02, len: 2.8, level: 0.6, space: 0.12, parts: [[1, 1, 0.9], [2, 0.6, 0.6], [3, 0.25, 0.3]] },
};

// Low notes ring longer than high ones, as on real bars and strings.
export const ringOf = (f, long) => Math.min(1.5, Math.max(0.55, (330 / f) ** 0.35)) * (long ? 1.9 : 1);
export const partial = (fr, level) => (fr > 5000 ? 0 : level * (fr > 2400 ? 2400 / fr : 1));
// Ears are keenest around 1 to 3 kHz, so higher notes play softer.
export const even = (m) => Math.min(1.2, Math.max(0.6, (520 / hz(m)) ** 0.35));

// Rough loudness weighting of the ear, times the 70 Hz high-pass in the mix.
const heard = (f) => (f ** 4 / (f ** 4 + 70 ** 4)) * (f ** 2 / (f ** 2 + 60 ** 2)) * (f > 1500 ? 1.6 : 1 + 0.6 * Math.max(0, (f - 700) / 800));

// Energy a struck note at gain 1 puts into the `win` seconds that start `late` seconds after it.
export function energy(n, win = 1, late = 0) {
  const spec = STRUCK[n.v];
  if (!spec) return 0;
  const f = hz(n.m), ring = ringOf(f, n.long);
  const a = Math.max(0, -late), b = Math.min(win - late, spec.len * ring);
  if (b <= a) return 0;
  let e = 0;
  for (const [ratio, level, decay] of spec.parts) {
    const amp = partial(f * ratio, level), tau = decay * ring;
    e += (amp * amp * heard(f * ratio) * tau) / 2 * (Math.exp((-2 * a) / tau) - Math.exp((-2 * b) / tau));
  }
  return e * (spec.level * even(n.m)) ** 2 * (1 + spec.space * (f > 220 ? 0.5 : 0.15));
}
