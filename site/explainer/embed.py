"""Adds narrated explainers to a gallery. Before the build, `prepare` takes the earlier animation out of each
entry that has an explainer and fits the player into the staged copy of the gallery's code, so that explainers
share its progress bar, chapter list and pin. After the build, `embed` adds the engine and the files."""
import hashlib, html, json, os, re, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ("scene.json.gz", "poster.jpg", "audio.mp3", "timing.json", "captions.vtt", "chapters.vtt", "explainer.json")
SHOWN = tuple(f for f in FILES if f != "poster.jpg")  # the first frame is drawn live
ENGINE, LICENSES = "explainer-3d.js", "LICENSES.txt"
BACKDROP = "transparent-1"  # marks an engine that can do what the player asks
HOLD = 0.6  # seconds a caption stays through a short pause, so the captions do not flicker
TALL = 150  # pixels a player adds beside its picture

SCENE = re.compile(r"^```manim\n[\s\S]*?^```\s*$", re.M)
FIGURE = re.compile(r"^## Figure[ \t]*\n.*?(?=^## |\Z)", re.S | re.M)
MARK = re.compile(r"^<!--\s*scene:.*?-->[ \t]*\n\n?", re.M)
SOUND = re.compile(r"^sound:.*(?:\n(?:[ \t].*|-(?: .*)?|(?=\n[ \t])))*\n", re.M)
CUE = re.compile(r"([\d:.]+) --> ([\d:.]+)[^\n]*\n([\s\S]+)")

# Changes to the staged gallery: file -> [(old, new)].
EDITS = {
    "scripts/compile.mjs": [
        (re.compile(r"\A"), "import { adopt, filmOf, paperScenes } from './films.mjs';\n"),
        ("return combine(all, held)", "return adopt(combine(all, held))"),
    ],
    "scripts/page.mjs": [
        (re.compile(r"\A"), "import { filmFigure, isFilm } from './films.mjs';\n"),
        ("function figure(p) {\n", "function figure(p) {\n  if (isFilm(p)) return filmFigure(p);\n"),
        ("+ disclose({ ...m, open: false }", "+ (isFilm(m) ? filmFigure(m) : '') + disclose({ ...m, open: false }"),
        ("({ ...m, open: false, animation: null }", "({ ...m, open: false, animation: isFilm(m) ? m.animation : null }"),
        ("  if (p.animation) {\n", f"  fixed += {TALL + 450} * members.filter(isFilm).length;\n  if (isFilm(p)) fixed += {TALL};\n  else if (p.animation) {{\n"),
    ],
    "src/controls.js": [
        (re.compile(r"\A"), "import { film } from './film.js';\n"),
        ("let active = null;\n", "let active = null;\nconst claim = (stop) => { if (active && active !== stop) active(); active = stop; };\n"),
        (re.compile(r"export function player\(fig, title, raw, PACE(, beside = null)?\) \{\n"),
         "export function player(fig, title, raw, PACE, beside = null) {\n  if (raw.film) return film(fig, raw, beside, claim);\n"),
    ],
    "src/scrubber.js": [
        ("function settled(scene, from, to) {\n", "function settled(scene, from, to) {\n  if (scene.settled) return scene.settled(from, to);\n"),
        ("thumb = (c) => createStage(", "thumb = (c) => stage.thumb?.(c) || createStage("),
    ],
    "src/main.js": [
        ("{ scene } = p;", "scene = (fig.closest('.sec') && p.parts?.find((q) => q.id === fig.dataset.film)?.scene) || p.scene;"),
    ],
}
# Only where the gallery can keep an animation in view.
PINNED = {
    "scripts/compile.mjs": [
        ("takeScenes(parts.Proof || '', anim)", "takeScenes(parts.Proof || '', filmOf(id) || anim)"),
        ("paperBody(parts.Proof || '', r, where)", "paperScenes(scenes, r, where, paperBody)"),
    ],
    "scripts/page.mjs": [
        ("filmFigure(p);", "filmFigure(p, keep);"),
        ("filmFigure(m)", "filmFigure(m, keep)"),
        ("const marked = (p) => p.body.includes(' data-scene=\"');", "const marked = (p) => isFilm(p) || p.body.includes(' data-scene=\"');"),
    ],
    "src/main.js": [
        ("[...p.el.querySelectorAll('.disclose[data-scenes]')]", "[...(fig.closest('.sec') || p.el).querySelectorAll('.disclose[data-scenes]')]"),
    ],
    "src/dock.js": [
        ("[...kept.entry.querySelectorAll('.more:not([hidden]) .paper')]",
         "[...(kept.fig.closest('.sec') || kept.entry).querySelectorAll('.more:not([hidden]) .paper')].filter((p) => (p.closest('.sec')?.querySelector('figure') || kept.fig) === kept.fig)"),
        ("    open();\n    film.stop();\n", "    open();\n    mine.side.take?.(film);\n    film.stop();\n"),
        ("!papers().some((p) => p.querySelector('[data-scene]'))", "!papers().some((p) => kept.side.take || p.querySelector('[data-scene]'))"),
        # The view menu of an explainer drives the pin.
        ("  button.disabled = false;\n", "  button.disabled = false;\n  film.pin = { wide: () => room() >= NARROWEST, on: () => !!kept && kept === mine && !!mode, mode: () => mode, side: () => mine?.side, split: (on) => setSplit(on) };\n"),
        ("    kept = mine;\n", "    kept = mine;\n    split = !!film.split;\n"),
        ("  copy.querySelector('.speed').before(", "  if (!film.take) copy.querySelector('.speed').before("),
        ("e.target.closest('button, .scrub, input, .now-list')", "e.target.closest('button, .scrub, input, .now-list, .menu') || kept.side.full?.()"),
        # A pinned explainer in full screen hides its proof, so the proof waits until it is back.
        ("function follow() {\n  if (!kept) return;", "function follow() {\n  if (!kept || kept.side.full?.()) return;"),
        ("addEventListener('resize', () => {\n  if (!kept) return;", "addEventListener('resize', () => {\n  if (!kept || kept.side.full?.()) return;"),
    ],
}


def read(p):
    with open(p, encoding="utf-8") as f: return f.read()


def write(p, s):
    with open(p, "w", encoding="utf-8") as f: f.write(s)


def clock(s): return f"{int(s // 60)}:{int(s % 60):02}"


def digest(b): return hashlib.sha256(b).hexdigest()[:10]


def secs(t):
    v = 0.0
    for x in t.split(":"): v = v * 60 + float(x)
    return v


def strip(entry):
    """An entry without its earlier animation, the caption of that animation and its sound marks."""
    head, sep, body = entry[4:].partition("\n---\n")
    if entry.startswith("---\n") and sep: entry = "---\n" + SOUND.sub("", head + "\n").rstrip("\n") + sep + body
    return FIGURE.sub("", SCENE.sub("", entry))


def motor():
    js = "/*!\n" + read(f"{HERE}/{LICENSES}").replace("*/", "* /") + "*/\n" + read(f"{HERE}/{ENGINE}")
    return f"engine.{digest(js.encode())}.js", js


def folder(i, d):
    tag = hashlib.sha256()
    for f in SHOWN:
        with open(f"{d}/{f}", "rb") as fh: tag.update(fh.read())
    return f"{i}.{tag.hexdigest()[:10]}"


def describe(i, d, engine):
    v = json.loads(read(f"{d}/timing.json"))
    cs = [(secs(m[1]), secs(m[2]), html.unescape(" ".join(m[3].split()))) for b in re.split(r"\n\s*\n", read(f"{d}/captions.vtt")) if (m := CUE.search(b))]
    ends = [n[0] if n[0] - c[1] < HOLD else c[1] for c, n in zip(cs, cs[1:] + [(1e9,)])]
    lines = [{"time": l["time"], "text": l["text"]} for l in v["lines"]]
    return {"duration": v["duration"], "chapters": v.get("chapters") or [], "lines": lines, "cues": [c[2] for c in cs],
            "scene": {"film": i, "src": f"{folder(i, d)}/", "engine": engine, "duration": v["duration"], "chapters": v.get("chapters") or [],
                      "cues": [[round(c[0], 3), round(e, 3)] for c, e in zip(cs, ends)], "spoken": [round(l["end"], 3) for l in v["lines"]]}}


def prepare(stage, found):
    """Fit the explainers in `found` ({id: folder}) into the copy of the gallery staged for building."""
    found = {i: d for i, d in found.items() if os.path.isfile(f"{stage}/proofs/{i}.md")}
    if not found: return
    for i in found:
        p, old = f"{stage}/proofs/{i}.md", f"{stage}/animations/{i}.json"
        s = read(p).replace("\r\n", "\n")
        # Markers beside an earlier animation belong to it.
        write(p, strip(MARK.sub("", s) if SCENE.search(s) else s))
        if os.path.isfile(old): os.remove(old)
    engine = motor()[0]
    write(f"{stage}/films.json", json.dumps({i: describe(i, d, engine) for i, d in found.items()}, ensure_ascii=False))
    shutil.copyfile(f"{HERE}/films.mjs", f"{stage}/scripts/films.mjs")
    shutil.copyfile(f"{HERE}/player.js", f"{stage}/src/film.js")
    write(f"{stage}/src/style.css", read(f"{stage}/src/style.css") + "\n" + read(f"{HERE}/player.css"))
    pinned = os.path.isfile(f"{stage}/src/dock.js")
    for f, edits in [*EDITS.items(), *(PINNED.items() if pinned else [])]:
        s = read(f"{stage}/{f}")
        for old, new in edits:
            s, n = old.subn(new, s) if hasattr(old, "subn") else (s.replace(old, new), s.count(old))
            if not n: sys.exit(f"{f} no longer fits the explainer player: {getattr(old, 'pattern', old)!r} is missing")
        write(f"{stage}/{f}", s)


def embed(out, found):
    """Add the files of the explainers that the gallery built in `out` shows. Returns their ids."""
    assets, shown = f"{out}/assets", set()
    if not found or not os.path.isdir(assets): return []
    for f in os.listdir(assets):
        if not f.endswith(".json"): continue
        with open(f"{assets}/{f}", encoding="utf-8") as fh: head = fh.read(200)
        if m := re.match(r'\{"film":"([^"]+)"', head): shown.add(m[1])
    if shown:
        name, js = motor()
        write(f"{assets}/{name}", js)
    for i in shown:
        to = f"{assets}/{folder(i, found[i])}"
        os.makedirs(to, exist_ok=True)
        for f in SHOWN: shutil.copyfile(f"{found[i]}/{f}", f"{to}/{f}")
    return sorted(shown)


def published(root):
    """The explainers published beside the proofs in ROOT."""
    base = f"{root}/proofs"
    return {i: f"{base}/{f}/{i}/explainer" for f in os.listdir(base) if os.path.isdir(f"{base}/{f}")
            for i in os.listdir(f"{base}/{f}") if os.path.isfile(f"{base}/{f}/{i}/explainer/explainer.json")} if os.path.isdir(base) else {}


def stage(root, work): prepare(work, published(root))


def site(root, out): return embed(out, published(root))
