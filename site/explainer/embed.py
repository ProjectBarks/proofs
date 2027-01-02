"""Adds narrated explainers to a built gallery. Each explainer takes the place of its entry's animation, and a switch
under it brings the animation back. The gallery's own code stays as it is."""
import hashlib, html, json, os, re, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ("scene.json.gz", "poster.jpg", "audio.mp3", "timing.json", "captions.vtt", "chapters.vtt", "explainer.json")
ENGINE, LICENSES = "explainer-3d.js", "LICENSES.txt"
INDEX = re.compile(r'(<script type="application/json" id="index">)(.*?)(</script>)', re.S)
TAG = re.compile(r"<(/?)([a-zA-Z][\w-]*)([^>]*)>")
VOID = {"br", "hr", "img", "input", "meta", "link", "wbr", "col", "source", "track"}
# What follows the place of an animation in an entry that has none.
AFTER = ("facts", "row", "disclose", "more", "under", "sec", "checks")
TALL = 290  # pixels a player adds beside its picture

icon = lambda d: f'<svg viewBox="0 0 20 20" width="20" height="20" aria-hidden="true">{d}</svg>'
PLAY = icon('<path d="M6 3.5v13l11-6.5z" fill="currentColor"/>')
SOUND = icon('<path d="M3 7.5h3l4.5-4v13L6 12.5H3z" fill="currentColor"/><path d="M13.5 7.2a4 4 0 0 1 0 5.6M16 4.8a7.4 7.4 0 0 1 0 10.4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/>')
FULL = icon('<path d="M3.5 7.5v-4h4M12.5 3.5h4v4M16.5 12.5v4h-4M7.5 16.5h-4v-4" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"/>')


def read(p):
    with open(p, encoding="utf-8") as f: return f.read()


def write(p, s):
    with open(p, "w", encoding="utf-8") as f: f.write(s)


def esc(s): return html.escape(str(s), quote=True)


def clock(s): return f"{int(s // 60)}:{int(s % 60):02}"


def digest(b): return hashlib.sha256(b).hexdigest()[:10]


def blocks(h, start=0, end=None):
    """[(start, end, tag, classes, id)] of the elements directly inside h[start:end]."""
    end = len(h) if end is None else end
    out, depth, cur, skip = [], 0, None, 0
    for m in TAG.finditer(h, start, end):
        if m.start() < skip: continue
        close, tag, attrs = m[1], m[2].lower(), m[3]
        # Formulas and drawings may leave their inner tags open.
        if tag in ("math", "svg") and not close and depth:
            skip = h.index(f"</{tag}>", m.end()) + len(tag) + 3; continue
        if close:
            depth -= 1
            if depth == 0: out.append((cur[0], m.end(), *cur[1:]))
            if depth < 0: break
            continue
        if depth == 0:
            cls, i = re.search(r'\bclass="([^"]*)"', attrs), re.search(r'\bid="([^"]*)"', attrs)
            cur = (m.start(), tag, set(cls[1].split()) if cls else set(), i[1] if i else "")
        if tag in VOID or attrs.endswith("/"):
            if depth == 0: out.append((m.start(), m.end(), *cur[1:]))
        else: depth += 1
    return out


def markup(i, e, base, title):
    D, ch = e["duration"], e.get("chapters") or []
    starts = [c["time"] for c in ch] or [0]
    pct = lambda v: f"{v / D * 100:.2f}%"
    segs = "".join(f'<div class="seg" data-at="{a}" style="left:{pct(a)};width:{pct(b - a)}"><div><i class="ahead"></i><i class="done"></i></div></div>'
                   for a, b in zip(starts, starts[1:] + [D]))
    now = ""
    if len(ch) > 1:
        rows = "".join(f'<button type="button" data-at="{c["time"]}"><span>{esc(c["title"])}</span><small>{clock(c["time"])}</small></button>' for c in ch)
        now = (f'<button type="button" class="now-name" aria-expanded="false"><span>{esc(ch[0]["title"])}</span></button>'
               f'<div class="now-list" role="group" aria-label="Chapters" hidden>{rows}</div>')
    name = esc(e.get("title") or title)
    return (f'<div class="film" role="region" aria-label="Explainer: {name}" data-film="{i}" data-length="{D}" data-src="{base}/">'
            f'<div class="screen"><img src="{base}/poster.jpg" alt="" loading="lazy" width="1280" height="720"><div role="img" aria-label="Explainer: {name}"></div></div>'
            f'<div class="subs"><div class="subs-idle on"><button type="button" class="big" aria-label="Play explainer: {name}">{PLAY}Watch the explanation</button></div></div>'
            f'<div class="scrub" role="slider" tabindex="0" aria-label="Position" aria-valuemin="0" aria-valuemax="{D}" aria-valuenow="0" aria-valuetext="0:00 of {clock(D)}">'
            f'<div class="segs">{segs}</div><i class="knob"></i><div class="peek" aria-hidden="true"><div class="peek-name"><span></span><b></b></div></div></div>'
            f'<div class="controls"><button type="button" class="play" aria-label="Play">{PLAY}</button>'
            f'<button type="button" class="sound" aria-label="Sound" aria-pressed="true" title="Turn sound off">{SOUND}</button>'
            f'<span class="time">0:00 / {clock(D)}</span><div class="now">{now}</div>'
            '<button type="button" class="cc" aria-label="Captions" aria-pressed="true" title="Turn captions off"><span>CC</span></button>'
            '<button type="button" class="speed" aria-label="Playback speed">1×</button>'
            f'<button type="button" class="full" aria-label="Full screen" title="Full screen">{FULL}</button></div></div>')


def place(h, film, start=0, end=None, logged=False):
    """h with the player put where the animation of the entry in h[start:end] is, or would be."""
    end = len(h) if end is None else end
    top = blocks(h, start, end)
    if logged:
        more = next((b for b in top if "more" in b[3]), None)
        if more:
            a, b = h.index(">", more[0]) + 1, more[1] - len("</div>")
            inner = blocks(h, a, b)
            fig = next((x for x in inner if x[2] == "figure"), None)
            if fig: return swap(h, fig, film)
            at = next((x[1] for x in reversed(inner) if "part" in x[2] and 'class="paper"' not in h[x[0]:x[1]]), a)
            return h[:at] + film + h[at:]
    fig = next((b for b in top if b[2] == "figure"), None)
    if fig: return swap(h, fig, film)
    # The checks of an entry may open it, so only what follows its text counts.
    seen = max((k for k, b in enumerate(top) if b[3] & {"part", "summary", "sec-head", "secs"}), default=0)
    at = next((b[0] for b in top[seen + 1:] if b[3] & set(AFTER)), end)
    return h[:at] + film + h[at:]


def swap(h, fig, film):
    a, b = fig[:2]
    return (h[:a] + film + "<figure hidden" + h[a + len("<figure"):b]
            + '<div class="film-switch"><button type="button">Show the earlier animation</button></div>' + h[b:])


def embed(out, found):
    """Put the explainers in `found` ({id: folder}) into the gallery built in `out`. Returns the ids shown."""
    if not found: return []
    assets, shown, info = f"{out}/assets", set(), {}
    for i, d in found.items():
        e = json.loads(read(f"{d}/explainer.json"))
        tag = hashlib.sha256()
        for f in FILES:
            with open(f"{d}/{f}", "rb") as fh: tag.update(fh.read())
        info[i] = (e, f"{i}.{tag.hexdigest()[:10]}")

    def fill(i, e, h, up, logged):
        film = lambda k: markup(k, info[k][0], f"{up}/assets/{info[k][1]}", e.get("title", k))
        for p in e.get("parts") or []:
            k = p["id"]
            if k not in info: continue
            sec = next((b for b in blocks(h) if b[4] == k and "sec" in b[3]), None)
            if sec:
                h = place(h, film(k), h.index(">", sec[0]) + 1, sec[1] - len("</section>")); shown.add(k)
        if i in info: h = place(h, film(i), logged=logged); shown.add(i)
        return h

    has = lambda e: e["id"] in info or any(p["id"] in info for p in e.get("parts") or [])
    css = re.sub(r"\s*\n\s*", " ", re.sub(r"/\*[\s\S]*?\*/", "", read(f"{HERE}/player.css"))).strip()
    engine = "/*!\n" + read(f"{HERE}/{LICENSES}").replace("*/", "* /") + "*/\n" + read(f"{HERE}/{ENGINE}")
    motor = f"engine.{digest(engine.encode())}.js"
    js = read(f"{HERE}/player.js").replace(f"./{ENGINE}", f"./{motor}")
    script = f"film.{digest(js.encode())}.js"
    pages = [(f"{out}/index.html", ".")] + [(f"{out}/{n}/index.html", "..") for n in sorted(os.listdir(out)) if os.path.isfile(f"{out}/{n}/index.html")]
    moved = {}
    for path, up in pages:
        page = read(path)
        m = INDEX.search(page)
        if not m: continue
        data = json.loads(m[2])
        if not any(map(has, data["entries"])): continue
        head, tail = page[:m.start()], page[m.end():]
        for n, e in enumerate(data["entries"]):
            if not has(e): continue
            logged = n >= data.get("novel", 0)
            if e.get("chunk"):
                c = e["chunk"]
                if c not in moved:
                    by = {x["id"]: (k, x) for k, x in enumerate(data["entries"])}
                    chunk = json.loads(read(f"{assets}/{c}.json"))
                    for k, h in chunk.items():
                        if k in by and has(by[k][1]): chunk[k] = fill(k, by[k][1], h, up, by[k][0] >= data.get("novel", 0))
                    s = json.dumps(chunk, ensure_ascii=False, separators=(",", ":"))
                    moved[c] = digest(s.encode())
                    write(f"{assets}/{moved[c]}.json", s)
                    os.remove(f"{assets}/{c}.json")
                if not logged: e["size"][0] += 40 if e.get("scene") else TALL + 450
            else:
                a = re.search(rf'<article class="entry[^"]*" id="{re.escape(e["id"])}">', head)
                if not a: continue
                b = head.index("</article>", a.end())
                head = head[:a.end()] + fill(e["id"], e, head[a.end():b], up, logged) + head[b:]
        for e in data["entries"]:
            if e.get("chunk") in moved: e["chunk"] = moved[e["chunk"]]
        head = head.replace("</head>", f"<style>{css}</style></head>", 1)
        tail = tail.replace("</body>", f'<script type="module" src="{up}/assets/{script}"></script></body>', 1)
        write(path, head + m[1] + json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c") + m[3] + tail)
    if shown:
        write(f"{assets}/{script}", js)
        write(f"{assets}/{motor}", engine)
    for i in shown:
        os.makedirs(f"{assets}/{info[i][1]}", exist_ok=True)
        for f in FILES: shutil.copyfile(f"{found[i]}/{f}", f"{assets}/{info[i][1]}/{f}")
    return sorted(shown)


def site(root, out):
    """The explainers published beside the proofs in ROOT."""
    base = f"{root}/proofs"
    found = {i: f"{base}/{f}/{i}/explainer" for f in os.listdir(base) if os.path.isdir(f"{base}/{f}")
             for i in os.listdir(f"{base}/{f}") if os.path.isfile(f"{base}/{f}/{i}/explainer/explainer.json")} if os.path.isdir(base) else {}
    return embed(out, found)
