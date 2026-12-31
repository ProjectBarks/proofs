// Replays a recorded Manim scene (see manim/record.py) on a canvas.

const FRAME_H = 8;
const lerp = (a, b, t) => a + (b - a) * t;
const clamp = (v) => Math.min(1, Math.max(0, v));

function curveAt(c, x) {
  const p = clamp(x) * (c.length - 1);
  const i = Math.min(c.length - 2, Math.floor(p));
  return lerp(c[i], c[i + 1], p - i);
}

export function decode(data) {
  const shapes = data.shapes.map(([flat, breaks = []]) => {
    const pts = new Float32Array(flat.length);
    let x = 0, y = 0;
    for (let i = 0; i < flat.length; i += 2) {
      x += flat[i]; y += flat[i + 1];
      pts[i] = x / data.grid; pts[i + 1] = y / data.grid;
    }
    return { pts, breaks: new Set(breaks) };
  });
  const states = data.states.map(([s, x, y, w, h, f, k, sw, behind]) => ({
    shape: shapes[s], x: x / data.unit, y: y / data.unit, w: w / data.unit, h: h / data.unit,
    fill: data.colors[f], stroke: data.colors[k], sw, behind: !!behind,
  }));
  return { ...data, states };
}

const css = (c) => `rgba(${c[0] | 0},${c[1] | 0},${c[2] | 0},${(c[3] / 255).toFixed(3)})`;
const mix = (a, b, t) => a.map((v, i) => lerp(v, b[i], t));

function trace(ctx, st, other, t, from, to) {
  const A = st.shape.pts;
  const B = other ? other.shape.pts : A;
  const n = (A.length / 2 - 1) / 2;
  const o = other || st;
  const X = (i) => lerp(st.x + A[2 * i] * st.w, o.x + B[2 * i] * o.w, t);
  const Y = (i) => -lerp(st.y + A[2 * i + 1] * st.h, o.y + B[2 * i + 1] * o.h, t);
  const lo = from * n, hi = to * n;
  const breaks = st.shape.breaks;
  ctx.beginPath();
  let pen = false;
  for (let c = Math.floor(lo); c < n && c < hi; c++) {
    if (breaks.has(c)) { pen = false; continue; }
    let x0 = X(2 * c), y0 = Y(2 * c), x1 = X(2 * c + 1), y1 = Y(2 * c + 1), x2 = X(2 * c + 2), y2 = Y(2 * c + 2);
    const a = Math.max(0, lo - c), b = Math.min(1, hi - c);
    if (a > 0 || b < 1) {
      const q = (p0, p1, p2, u) => lerp(lerp(p0, p1, u), lerp(p1, p2, u), u);
      const ax = q(x0, x1, x2, a), ay = q(y0, y1, y2, a), bx = q(x0, x1, x2, b), by = q(y0, y1, y2, b);
      const w0 = (1 - a) * (1 - b), w1 = (1 - a) * b + a * (1 - b), w2 = a * b;
      x1 = w0 * x0 + w1 * x1 + w2 * x2; y1 = w0 * y0 + w1 * y1 + w2 * y2;
      x0 = ax; y0 = ay; x2 = bx; y2 = by;
    }
    if (!pen) { ctx.moveTo(x0, y0); pen = true; }
    ctx.quadraticCurveTo(x1, y1, x2, y2);
  }
}

// Thumbnails thicken bare strokes so they stay visible.
let boost = 1;

function paint(ctx, st, other, t, from = 0, to = 1) {
  if (to - from <= 1e-4) return;
  const fill = other ? mix(st.fill, other.fill, t) : st.fill;
  const stroke = other ? mix(st.stroke, other.stroke, t) : st.stroke;
  const sw = other ? lerp(st.sw, other.sw, t) : st.sw;
  const doFill = fill[3] > 1, doStroke = sw > 0.01 && stroke[3] > 1;
  if (!doFill && !doStroke) return;
  trace(ctx, st, other, t, from, to);
  const line = () => { ctx.strokeStyle = css(stroke); ctx.lineWidth = sw * 0.01 * (doFill ? 1 : boost); ctx.stroke(); };
  if (doStroke && st.behind) line();
  if (doFill) { ctx.fillStyle = css(fill); ctx.fill(); }
  if (doStroke && !st.behind) line();
}

export function createStage(canvas, raw, mini = null, scene = null) {
  const d = mini || scene || decode(raw);
  const ctx = canvas.getContext('2d');
  let now = 0;

  function drawItem(id, ms) {
    if (id >= 0) return paint(ctx, d.states[id], null, 0);
    const chain = d.items[-1 - id];
    let tw = chain[0];
    for (const c of chain) if (ms >= c[2]) tw = c;
    const [i, j, t0, t1, cv, ca, cb] = tw;
    const x = t1 > t0 ? clamp((ms - t0) / (t1 - t0)) : 1;
    const a = d.states[i], b = d.states[j];
    const from = ca === undefined ? 0 : curveAt(d.curves[ca], x);
    const to = cb === undefined ? 1 : curveAt(d.curves[cb], x);
    if (i === j) return paint(ctx, a, null, 0, from, to);
    const t = curveAt(d.curves[cv], x);
    if (a.shape.pts.length === b.shape.pts.length) return paint(ctx, a, b, t, from, to);
    ctx.globalAlpha = 1 - clamp(t); paint(ctx, a, null, 0);
    ctx.globalAlpha = clamp(t); paint(ctx, b, null, 0);
    ctx.globalAlpha = 1;
  }

  function draw(time = now) {
    now = time;
    const ms = time * 1000;
    let lo = 0, hi = d.segments.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (d.segments[mid][0] <= ms) lo = mid; else hi = mid - 1;
    }
    const [start, , list] = d.segments[lo];
    const k = canvas.height / FRAME_H;
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    ctx.setTransform(k, 0, 0, k, canvas.width / 2, canvas.height / 2);
    ctx.lineJoin = 'round';
    ctx.lineCap = 'round';
    boost = mini ? 2.2 : 1;
    for (const id of d.lists[list]) drawItem(id, ms - start);
    boost = 1;
  }

  if (mini) return { draw };

  new ResizeObserver(() => {
    const r = Math.min(window.devicePixelRatio || 1, 2.5);
    canvas.width = Math.round(canvas.clientWidth * r);
    canvas.height = Math.round(canvas.clientHeight * r);
    draw();
  }).observe(canvas);

  return { draw, duration: d.duration, poster: d.poster, scene: d };
}
