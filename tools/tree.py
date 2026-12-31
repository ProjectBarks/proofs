"""The layout both repositories share: proofs/<field>/<id>/ and collections/<id>/."""
import hashlib, json, os, re

FIELDS = {
    "algebra": "Algebra", "analysis": "Analysis", "combinatorics": "Combinatorics",
    "computer-science": "Computer science", "dynamical-systems": "Dynamical systems",
    "game-theory": "Game theory", "geometry": "Geometry", "graph-theory": "Graph theory",
    "information-theory": "Information theory", "logic": "Logic",
    "mathematical-physics": "Mathematical physics", "number-theory": "Number theory",
    "probability": "Probability", "topology": "Topology", "other": "Other",
}
STATUS = {"new": "New result", "likely-new": "Likely new", "previously-solved": "Rediscovered"}
KIND = {"lean": "Lean proof", "paper": "Paper proof"}
# The only metadata a published proof carries.
PUBLIC_META = ("id", "title", "field", "kind", "status", "outcome", "importance", "summary", "why_it_matters",
               "question", "source", "source_url", "earlier_work", "checked_by")
PUBLIC_FILES = re.compile(r"(claim\.md|proof\.md|LICENSE[\w.-]*|gallery/(entry\.md|animation\.json|checks\.json)|"
                          r"lean/(companions/[\w-]+/)?(Challenge\.lean|Solution\.lean|spec\.json)|"
                          r"lean/companions/[\w-]+/proof\.md|lean/modules/[\w/.-]+\.lean)")


def read(p, default=None):
    try:
        with open(p, encoding="utf-8") as f: return json.load(f)
    except (OSError, ValueError): return default


def text(p):
    try:
        with open(p, encoding="utf-8", errors="replace") as f: return f.read()
    except OSError: return ""


def dump(o): return json.dumps(o, indent=1, ensure_ascii=False) + "\n"


def sha(b): return hashlib.sha256(b).hexdigest()


def fsha(p):
    with open(p, "rb") as f: return sha(f.read())


def write(p, data):
    """Write only when the content differs. Returns whether it wrote."""
    if isinstance(data, str): data = data.encode()
    try:
        if os.path.getsize(p) == len(data):
            with open(p, "rb") as f:
                if f.read() == data: return False
    except OSError: os.makedirs(os.path.dirname(p) or ".", exist_ok=True)
    with open(p, "wb") as f: f.write(data)
    return True


def files(d):
    """Relative paths of the regular files below d, sorted."""
    out = []
    for top, ds, fs in os.walk(d):
        ds[:] = [x for x in ds if x != ".git"]
        for f in fs:
            p = os.path.join(top, f)
            if not os.path.islink(p): out.append(os.path.relpath(p, d))
    return sorted(out)


def prune(d):
    for top, ds, fs in os.walk(d, topdown=False):
        if not os.listdir(top): os.rmdir(top)


def front(src):
    """(front matter, body) of a gallery entry."""
    m = re.match(r"---\n(.*?)\n---\n", src, re.S)
    return (m[1], src[m.end():]) if m else ("", src)


def field_of(fm, key):
    """One top-level scalar of YAML front matter, unquoted."""
    m = re.search(rf"^{key}:[ \t]*(.*(?:\n(?:[ \t]+.*|(?=\n)))*)", fm, re.M)
    if not m: return ""
    v = m[1].strip()
    if v[:1] in "|>": v = v.split("\n", 1)[1] if "\n" in v else ""
    v = " ".join(v.split())
    if len(v) > 1 and v[0] == v[-1] == '"':
        try: return json.loads(v)
        except ValueError: return v[1:-1]
    if len(v) > 1 and v[0] == v[-1] == "'": return v[1:-1].replace("''", "'")
    return v


def list_of(fm, key):
    m = re.search(rf"^{key}:(.*(?:\n[ \t]*-.*)*)", fm, re.M)
    return re.findall(r"[a-z0-9][\w-]*", re.sub(r"#.*", "", m[1])) if m else []


def proofs(root):
    """{id: folder relative to root} for every proof in the tree."""
    out, base = {}, os.path.join(root, "proofs")
    for f in sorted(os.listdir(base)) if os.path.isdir(base) else []:
        if not os.path.isdir(os.path.join(base, f)): continue
        for i in sorted(os.listdir(os.path.join(base, f))):
            if os.path.isfile(os.path.join(base, f, i, "meta.json")): out[i] = f"proofs/{f}/{i}"
    return out


def collections(root):
    base = os.path.join(root, "collections")
    return {i: f"collections/{i}" for i in (sorted(os.listdir(base)) if os.path.isdir(base) else [])
            if os.path.isfile(os.path.join(base, i, "entry.md"))}


def units(d):
    """Lean proofs of one proof folder, as folders relative to d."""
    out = ["lean"] if os.path.isfile(f"{d}/lean/spec.json") else []
    c = f"{d}/lean/companions"
    if os.path.isdir(c): out += [f"lean/companions/{n}" for n in sorted(os.listdir(c)) if os.path.isfile(f"{c}/{n}/spec.json")]
    return out


def prose(s):
    """Gallery text made readable on GitHub: no color macros, no links to gallery anchors."""
    s = re.sub(r"\[(.*?)\]\(#[\w-]+\)", r"\1", s)
    while m := re.search(r"\\(?:blue|gold|teal|red|green)\s*\{", s):
        j, depth = m.end(), 1
        while depth and j < len(s):
            depth += (s[j] == "{") - (s[j] == "}"); j += 1
        s = s[:m.start()] + "{" + s[m.end():j] + s[j:]
    return s


def cell(s): return " ".join(str(s).split()).replace("|", "\\|")


def readme(d, meta, links=()):
    """README.md of one proof, drawn only from its public metadata and the files present."""
    has = lambda f: os.path.isfile(f"{d}/{f}")
    facts = [KIND.get(meta.get("kind"), ""), STATUS.get(meta.get("status"), ""),
             {"proved": "Statement proved", "disproved": "Statement disproved"}.get(meta.get("outcome"), ""),
             FIELDS.get(meta.get("field"), "")]
    if meta.get("importance") is not None: facts.append(f"Importance {meta['importance']:g} of 100")
    o = [f"# {meta['title']}", "", " · ".join(f for f in facts if f), ""]
    if meta.get("summary"): o += [prose(meta["summary"]), ""]
    for k, h in (("why_it_matters", "Why it matters"), ("question", "The question")):
        if meta.get(k): o += [f"## {h}", "", prose(meta[k]), ""]
    src, url = meta.get("source", ""), meta.get("source_url", "")
    if src or url: o += ["## Source", "", " ".join(x for x in (prose(src), f"<{url}>" if url and url not in src else "") if x), ""]
    if meta.get("earlier_work"): o += ["## Earlier work", "", prose(meta["earlier_work"]), ""]
    if meta.get("checked_by"): o += ["## How it was checked", "", prose(meta["checked_by"]), ""]
    o += ["## Files", ""]
    for f, what in (("claim.md", "The claim"), ("proof.md", "The written proof"), ("gallery/entry.md", "The gallery entry"),
                    ("gallery/checks.json", "What was proved and how it was checked")):
        if has(f): o.append(f"- [{f}]({f}): {what}")
    for u in units(d):
        spec = read(f"{d}/{u}/spec.json", {})
        name = "Main Lean proof" if u == "lean" else "Companion Lean proof: " + os.path.basename(u).replace("-", " ")
        parts = [f"[statement]({u}/Challenge.lean)" if has(f"{u}/Challenge.lean") else f"statement `{spec.get('decl')}` in `{spec.get('module')}`",
                 f"[proof]({u}/Solution.lean)"]
        if has(f"{u}/proof.md"): parts.append(f"[written version]({u}/proof.md)")
        o.append(f"- {name}: " + ", ".join(parts))
    if os.path.isdir(f"{d}/lean/modules"): o.append("- [lean/modules](lean/modules): the same proof split into modules")
    o += [f"- [{f}]({f}): licence of reused material" for f in sorted(os.listdir(d)) if f.startswith("LICENSE")]
    o += [f"- {l}" for l in links]
    return "\n".join(o) + "\n"


def index(root, intro):
    """Write proofs/README.md and one README.md per field."""
    P = proofs(root)
    by = {}
    for i, d in P.items(): by.setdefault(d.split("/")[1], []).append((d, read(f"{root}/{d}/meta.json", {})))
    top = ["# Proofs", "", intro, ""]
    if not P: top += ["No proofs have been published yet.", ""]
    else:
        top += [f"{len(P)} proofs in {len(by)} fields.", "", "| Field | Proofs |", "|---|---|"]
        top += [f"| [{FIELDS.get(f, f)}]({f}/README.md) | {len(v)} |" for f, v in sorted(by.items())] + [""]
    C = collections(root)
    if C:
        top += ["## Collections", "", "Related proofs that the gallery shows together.", ""]
        for i, d in C.items():
            fm = front(text(f"{root}/{d}/entry.md"))[0]
            ms = ", ".join(f"[{m}]({os.path.relpath(P[m], 'proofs')}/README.md)" for m in list_of(fm, "combines") if m in P)
            top.append(f"- [{field_of(fm, 'title')}](../{d}/entry.md): {ms}")
        top.append("")
    for f, v in sorted(by.items()):
        v.sort(key=lambda x: (x[1].get("status") == "previously-solved", -(x[1].get("importance") or 0), x[0]))
        rows = ["| Proof | Kind | Status | Importance |", "|---|---|---|---|"]
        rows += [f"| [{cell(m.get('title', d))}]({os.path.basename(d)}/README.md) | {KIND.get(m.get('kind'), '')} | "
                 f"{STATUS.get(m.get('status'), '')} | {'' if m.get('importance') is None else format(m['importance'], 'g')} |" for d, m in v]
        write(f"{root}/proofs/{f}/README.md", "\n".join([f"# {FIELDS.get(f, f)}", "", "[All fields](../README.md)", "", *rows]) + "\n")
        top += [f"## {FIELDS.get(f, f)}", ""] + [r.replace("](", f"]({f}/") for r in rows] + [""]
    write(f"{root}/proofs/README.md", "\n".join(top))


def content(d):
    """Fingerprint of the proof itself in folder d."""
    fs = [f"{u}/{f}" for u in units(d) for f in ("Challenge.lean", "Solution.lean", "spec.json")]
    if not os.path.isfile(f"{d}/lean/spec.json"): fs += ["claim.md", "proof.md"]
    return sha(json.dumps([[f, fsha(f"{d}/{f}")] for f in fs if os.path.isfile(f"{d}/{f}")]).encode())


def drop_key(fm, key):
    """Front matter without one top-level key and its continuation lines."""
    return re.sub(rf"^{key}:.*(?:\n(?:[ \t].*|-(?: .*)?|(?=\n[ \t])))*(?:\n|$)", "", fm, flags=re.M).rstrip("\n")


def entry(fm, body): return f"---\n{fm}\n---\n{body}"


def unlink(src, keep):
    """A gallery entry without links to entries outside `keep`."""
    fm, body = front(src)
    rel = list_of(fm, "related")
    if any(r not in keep for r in rel):
        fm = drop_key(fm, "related")
        left = [r for r in rel if r in keep]
        if left: fm += f"\nrelated: [{', '.join(left)}]"
    fix = lambda s: re.sub(r"\[([^\]\n]+)\]\(#([\w-]+)\)", lambda m: m[0] if m[2] in keep else m[1], s)
    return entry(fix(fm), fix(body))


def section(body, name):
    m = re.search(rf"^## {name}[ \t]*\n(.*?)(?=^## |\Z)", body, re.S | re.M)
    return m[1].strip() if m else ""


def lead(body):
    return re.split(r"^##+ ", body, maxsplit=1, flags=re.M)[0].strip()
