"""The layout of this repository: proofs/<field>/<id>/, with metadata and tooling in site/."""
import hashlib, json, os, re

META = "site/proofs.json"  # {id: metadata}
GROUPS = "site/collections"  # <id>.md, entries that combine several proofs

KIND = {"lean": "Lean proof", "paper": "Paper proof"}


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


def front(src):
    """(front matter, body) of a gallery entry."""
    m = re.match(r"---\n(.*?)\n---\n", src, re.S)
    return (m[1], src[m.end():]) if m else ("", src)


def list_of(fm, key):
    m = re.search(rf"^{key}:(.*(?:\n[ \t]*-.*)*)", fm, re.M)
    return re.findall(r"[a-z0-9][\w-]*", re.sub(r"#.*", "", m[1])) if m else []


def meta(root):
    """{id: metadata} for every proof in the tree."""
    return {i: m for i, m in sorted((read(f"{root}/{META}", {}) or {}).items()) if os.path.isdir(f"{root}/proofs/{m['field']}/{i}")}


def proofs(root):
    """{id: folder relative to root} for every proof in the tree."""
    return {i: f"proofs/{m['field']}/{i}" for i, m in meta(root).items()}


def collections(root):
    """{id: file relative to root} for every combined entry."""
    return {f[:-3]: f"{GROUPS}/{f}" for f in files(f"{root}/{GROUPS}") if f.endswith(".md")}


def units(d):
    """Lean proofs of one proof folder, as folders relative to d."""
    out = ["lean"] if os.path.isfile(f"{d}/lean/spec.json") else []
    c = f"{d}/lean/companions"
    if os.path.isdir(c): out += [f"lean/companions/{n}" for n in sorted(os.listdir(c)) if os.path.isfile(f"{c}/{n}/spec.json")]
    return out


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
