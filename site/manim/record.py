"""Run a ManimGL scene without rendering pixels and record its vector shapes and tweens.

Usage: python record.py scene.py out.json
The browser replays out.json with src/player.js.
"""
import importlib.util
import json
import sys

import numpy as np
from manimlib import (Animation, AnimationGroup, DrawBorderThenFill, ShowPartial, Succession,
                      Transform, VFadeIn, VMobject, VShowPassingFlash, linear)
from manimlib.animation.animation import prepare_animation
from manimlib.animation.fading import VFadeOut
from manimlib.scene.scene import Scene
from manimlib.utils.family_ops import extract_mobject_family_members

U = 400  # stored units per Manim unit
Q = 2000  # shape grid
STEPS = 24


class Table:
    def __init__(self):
        self.rows, self.index = [], {}

    def put(self, row):
        key = json.dumps(row, separators=(",", ":"))
        if key not in self.index:
            self.index[key] = len(self.rows)
            self.rows.append(row)
        return self.index[key]


class Recorder:
    def __init__(self):
        self.shapes, self.colors, self.states, self.curves, self.items = (Table() for _ in range(5))
        self.segments = []
        self.cache = {}
        self.warned = set()

    def color(self, rgba):
        c = [int(round(float(v) * 255)) for v in np.clip(rgba, 0, 1)]
        return self.colors.put(c)

    def curve(self, f):
        return self.curves.put([round(float(f(i / STEPS)), 3) for i in range(STEPS + 1)])

    def shape(self, pts):
        """Return (shape id, box). Shapes are stored in a unit box so repeats are shared."""
        lo, hi = pts.min(0), pts.max(0)
        size = hi - lo
        norm = (pts - lo) / np.where(size > 1e-6, size, 1)
        q = np.rint(norm * Q).astype(int)
        a0, h, a1 = pts[0:-1:2], pts[1::2], pts[2::2]
        breaks = np.nonzero((a0 == h).all(1) & (abs(h - a1) > 1e-4).any(1))[0].tolist()
        flat = np.diff(q, axis=0, prepend=np.zeros((1, 2), int)).ravel().tolist()
        box = [int(round(v * U)) for v in (*lo, *size)]
        return self.shapes.put([flat, breaks] if breaks else [flat]), box

    def state(self, m, fill=None, stroke=None, width=None):
        d = m.data
        if len(d) < 3:
            return None
        raw = d.tobytes()
        hit = self.cache.get(raw) if fill is None and stroke is None and width is None else None
        if hit is not None:
            return hit
        pts = d["point"][:, :2].astype(float)
        f = d["fill_rgba"][0] if fill is None else fill
        s = d["stroke_rgba"][0] if stroke is None else stroke
        w = float(d["stroke_width"].max()) if width is None else width
        sid, box = self.shape(pts)
        row = [sid, *box, self.color(f), self.color(s), round(w, 2)]
        if getattr(m, "stroke_behind", False) and w > 0:
            row.append(1)
        out = self.states.put(row)
        if fill is None and stroke is None and width is None:
            self.cache[raw] = out
        return out

    def visible(self, sid):
        if sid is None:
            return False
        r = self.states.rows[sid]
        return self.colors.rows[r[5]][3] > 0 or (r[7] > 0 and self.colors.rows[r[6]][3] > 0)

    def tween(self, a, b, t0, t1, curve, trim=None):
        """One tween: [from, to, start ms, end ms, curve, trim-start curve, trim-end curve]."""
        if a == b and trim is None:
            return [a, a, 0, 0, 0]
        row = [a, b, round(t0 * 1000), round(t1 * 1000), curve]
        return row + trim if trim else row

    def segment(self, t, dur, items):
        keep = []
        for it in items:
            if isinstance(it, int):
                if self.visible(it):
                    keep.append(it)
                continue
            if not any(self.visible(x[0]) or self.visible(x[1]) for x in it):
                continue
            if all(x[0] == x[1] == it[0][0] and len(x) == 5 for x in it):
                keep.append(it[0][0])
                continue
            keep.append(-1 - self.items.put(it))
        seg = [round(t * 1000), round(dur * 1000), self.lists.put(keep)]
        if self.segments and self.segments[-1][0] == seg[0]:
            self.segments[-1] = seg
        else:
            self.segments.append(seg)

    def dump(self):
        return {k: getattr(self, k).rows for k in ("shapes", "colors", "states", "curves", "items", "lists")} | {"segments": self.segments, "unit": U, "grid": Q}


def leaves(scene):
    out, seen = [], set()
    for m in extract_mobject_family_members(scene.mobjects, exclude_pointless=True):
        if m is scene.frame or id(m) in seen:
            continue
        seen.add(id(m))
        if isinstance(m, VMobject):
            out.append(m)
        elif type(m).__name__ not in scene._rec.warned and len(m.data) and "rgba" in (m.data.dtype.names or ()):
            scene._rec.warned.add(type(m).__name__)
            print(f"warning: {type(m).__name__} cannot be drawn in the page", file=sys.stderr)
    return out


def snapshot(scene):
    return [s for s in (scene._rec.state(m) for m in leaves(scene)) if s is not None]


SUPPORTED = (Transform, ShowPartial, DrawBorderThenFill, VFadeIn, VShowPassingFlash)


def supported(a):
    if isinstance(a, Succession):
        return False
    if isinstance(a, AnimationGroup):
        return type(a).interpolate is AnimationGroup.interpolate and all(supported(x) for x in a.animations)
    if type(a).interpolate is not Animation.interpolate or type(a).interpolate_mobject is not Animation.interpolate_mobject:
        return False
    if a.mobject.has_updaters():
        return False
    return isinstance(a, SUPPORTED) and type(a).interpolate_submobject in {c.interpolate_submobject for c in (*SUPPORTED, VFadeOut)}


def collect(rec, a, t0, t1, out):
    span = t1 - t0
    if isinstance(a, AnimationGroup):
        total = a.max_end_time or 1
        for sub, s, e in a.anims_with_timings:
            collect(rec, sub, t0 + span * s / total, t0 + span * e / total, out)
        return
    if a.time_span is not None:
        s, e = a.time_span
        t0, t1 = t0 + span * s / a.run_time, t0 + span * e / a.run_time
        span = t1 - t0
    n = len(a.families)
    full = (n - 1) * a.lag_ratio + 1
    rate = a.rate_func
    for i, fam in enumerate(a.families):
        m, start = fam[0], fam[1]
        if not isinstance(m, VMobject) or len(start.data) < 3:
            continue
        u0 = t0 + span * i * a.lag_ratio / full
        u1 = u0 + span / full
        if isinstance(a, Transform):
            tw = [rec.tween(rec.state(start), rec.state(fam[2]), u0, u1, rec.curve(rate))]
        elif isinstance(a, ShowPartial):
            st = rec.state(start)
            tw = [rec.tween(st, st, u0, u1, rec.curve(linear), [rec.curve(lambda x: a.get_bounds(rate(x))[0]), rec.curve(lambda x: a.get_bounds(rate(x))[1])])]
        elif isinstance(a, VShowPassingFlash):
            st, w = rec.state(start), a.time_width / 2
            mid = lambda x: -w + (1 + 2 * w) * rate(x)
            tw = [rec.tween(st, st, u0, u1, rec.curve(linear), [rec.curve(lambda x: min(1, max(0, mid(x) - w))), rec.curve(lambda x: min(1, max(0, mid(x) + w)))])]
        elif isinstance(a, DrawBorderThenFill):
            o, st = rec.state(fam[2]), rec.state(start)
            um = (u0 + u1) / 2
            tw = [rec.tween(o, o, u0, um, rec.curve(linear), [rec.curve(lambda x: 0), rec.curve(lambda x: 2 * rate(x / 2))]),
                  rec.tween(o, st, um, u1, rec.curve(lambda x: 2 * rate(0.5 + x / 2) - 1))]
        else:
            f, s = start.data["fill_rgba"][0].copy(), start.data["stroke_rgba"][0].copy()
            f[3] = s[3] = 0
            hidden, st = rec.state(start, fill=f, stroke=s), rec.state(start)
            pair = (st, hidden) if isinstance(a, VFadeOut) else (hidden, st)
            tw = [rec.tween(*pair, u0, u1, rec.curve(rate))]
        out[id(m)] = tw


def sampled(scene, anims, dur):
    """Fallback for updaters and custom animations: short linear steps."""
    rec, t0 = scene._rec, scene.time
    n = max(2, int(dur * 15))
    lin = rec.curve(linear)

    def step(k):
        for a in anims:
            a.interpolate(k / n * min(1, dur / a.run_time) if a.run_time else 1)

    step(0)
    prev = [(id(m), rec.state(m)) for m in leaves(scene)]
    for k in range(1, n + 1):
        for a in anims:
            a.update_mobjects(dur / n)
        step(k)
        scene.update_mobjects(dur / n)
        cur = [(id(m), rec.state(m)) for m in leaves(scene)]
        before = dict(prev)
        items = [[rec.tween(before.get(i, s), s, 0, dur / n, lin)] for i, s in cur if s is not None]
        rec.segment(t0 + dur * (k - 1) / n, dur / n, items)
        prev = cur


def play(self, *proto, run_time=None, rate_func=None, lag_ratio=None):
    if not proto:
        return
    anims = [prepare_animation(p) for p in proto]
    for a in anims:
        a.update_rate_info(run_time, rate_func, lag_ratio)
    dur = float(self.get_run_time(anims))
    self.begin_animations(anims)
    if all(supported(a) for a in anims) and not self.should_update_mobjects():
        tweens = {}
        for a in anims:
            collect(self._rec, a, 0, float(a.run_time), tweens)
        items = []
        for m in leaves(self):
            it = tweens.get(id(m))
            if it is None:
                it = self._rec.state(m)
            if it is not None:
                items.append(it)
        self._rec.segment(self.time, dur, items)
    else:
        sampled(self, anims, dur)
    self.time += dur
    self.finish_animations(anims)
    self.num_plays += 1
    self._rec.segment(self.time, 0, snapshot(self))


def wait(self, duration=None, stop_condition=None, **_):
    dur = self.default_wait_time if duration is None else duration
    if self.should_update_mobjects():
        sampled(self, [], dur)
    else:
        self._rec.segment(self.time, dur, snapshot(self))
    self.time += dur
    self.num_plays += 1


def main(src, dst):
    spec = importlib.util.spec_from_file_location("scene", src)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    found = [c for c in vars(mod).values() if isinstance(c, type) and issubclass(c, Scene) and c.__module__ == "scene"]
    if len(found) != 1:
        sys.exit("Define exactly one ProofScene subclass.")
    cls = type(found[0].__name__, (found[0],), {"play": play, "wait": wait, "assemble_render_groups": lambda self: None})
    scene = cls(skip_animations=True)
    scene._rec = Recorder()
    scene._rec.lists = Table()
    scene.setup()
    scene.construct()
    scene._rec.segment(scene.time, 0, snapshot(scene))
    data = scene._rec.dump() | scene.meta() | {"duration": round(scene.time, 3)}
    with open(dst, "w") as f:
        json.dump(data, f, separators=(",", ":"))


if __name__ == "__main__":
    main(*sys.argv[1:3])
