#!/usr/bin/env python3
"""Build the gallery site from the proofs in this repository.

  gallery.py [--out DIR] [--all | --curated] [--root DIR]

The site goes to .site/dist unless --out says otherwise. Proofs with gallery/entry.md are shown as written there.
Others get a plain entry made from meta.json, claim.md and proof.md. --curated leaves those out, which is the
default when a publish/ folder exists; --all includes them."""
import argparse, json, os, re, shutil, subprocess, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tree

TOPIC = {"graph-theory": "Networks", "combinatorics": "Networks", "computer-science": "Networks",
         "information-theory": "Networks", "game-theory": "Networks", "geometry": "Geometry", "topology": "Geometry",
         "algebra": "Algebra and order", "number-theory": "Algebra and order", "logic": "Algebra and order",
         "analysis": "Analysis", "dynamical-systems": "Analysis", "probability": "Analysis",
         "mathematical-physics": "Analysis"}
LEAD = "Open questions in mathematics that we settled, each with a proof checked independently in Lean."


def flat(s):
    """Markdown without headings or fences that the gallery would read as its own structure."""
    s = re.sub(r"<!--[\s\S]*?-->", "", s)
    s = re.sub(r"(?m)^[ \t]*(```|~~~).*$", "", s)
    s = re.sub(r"(?m)^#{1,6}[ \t]+(.*?)[ \t#]*$", lambda m: f"**{m[1].replace('**', '')}**", s)
    return re.sub(r"(?m)^[ \t]*#", r"\\#", s).strip()


def fallback(i, d):
    m = tree.read(f"{d}/meta.json", {})
    title = m.get("title") or i
    claim, proof = tree.text(f"{d}/claim.md"), tree.text(f"{d}/proof.md")
    summary = flat(m.get("summary") or "") or title
    claim = flat(tree.section(claim, "Claim") or re.sub(r"(?m)\A\s*# .*\n", "", claim)) or summary
    proof = flat(re.sub(r"\A> Written proof\..*\n", "", proof))
    src, url = m.get("source", ""), m.get("source_url", "")
    if url and url not in src: src = f"{src} [Link]({url})".strip()
    status, before = m.get("status", "likely-new"), m.get("earlier_work", "")
    if status == "previously-solved" and not re.search(r"\]\(https?:", before):
        if not url: return None
        before = f"{before} [Source]({url})".strip()
    return {"id": i, "title": title, "status": status, "topic": TOPIC.get(m.get("field")),
            "importance": max(0, min(100, m.get("importance") or 0)), "source": src or "Not recorded",
            "priority": before or "No earlier proof is known.",
            "checked": m.get("checked_by") or tree.KIND.get(m.get("kind"), "Proof"),
            "summary": summary, "background": flat(m.get("why_it_matters") or ""),
            "question": flat(m.get("question") or ""), "claim": claim, "proof": proof}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--out")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--all", dest="every", action="store_true", default=None)
    g.add_argument("--curated", dest="every", action="store_false")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    every = not os.path.isdir(f"{root}/publish") if a.every is None else a.every
    app, work = f"{root}/gallery", f"{root}/.site"
    out = os.path.abspath(a.out or f"{work}/dist")
    stage = f"{work}/app"

    if not os.path.isdir(f"{app}/node_modules"):
        subprocess.run(["npm", "ci", "--no-audit", "--no-fund"], cwd=app, check=True)
    shutil.rmtree(stage, ignore_errors=True)
    shutil.copytree(app, stage, ignore=shutil.ignore_patterns("node_modules", "dist", "_*"))
    os.symlink(f"{app}/node_modules", f"{stage}/node_modules")
    for sub in ("proofs", "animations", "checks"): os.makedirs(f"{stage}/{sub}", exist_ok=True)

    entries, plain, paper = {}, [], False
    for i, d in tree.proofs(root).items():
        d = f"{root}/{d}"
        if os.path.isfile(f"{d}/gallery/entry.md"):
            entries[i] = tree.text(f"{d}/gallery/entry.md")
            for sub, f in (("animations", "animation"), ("checks", "checks")):
                if os.path.isfile(f"{d}/gallery/{f}.json"): shutil.copyfile(f"{d}/gallery/{f}.json", f"{stage}/{sub}/{i}.json")
        elif every and (e := fallback(i, d)): plain.append(e)
        else: continue
        paper |= (tree.read(f"{d}/meta.json") or {}).get("kind") == "paper"
    shown = set(entries) | {e["id"] for e in plain}
    for c, d in tree.collections(root).items():
        s = tree.text(f"{root}/{d}/entry.md")
        if set(tree.list_of(tree.front(s)[0], "combines")) <= set(entries): entries[c] = s
    for i, s in entries.items(): tree.write(f"{stage}/proofs/{i}.md", tree.unlink(s, shown | set(entries)))

    if paper:  # the stock sentence promises a Lean proof for every entry
        p = f"{stage}/scripts/page.mjs"
        tree.write(p, tree.text(p).replace(LEAD, "Open questions in mathematics that we settled. Each entry says how its proof was checked."))
    run = lambda *cmd: subprocess.run(cmd, cwd=stage, check=True)
    if plain:
        shutil.copyfile(f"{HERE}/gallery_fallback.mjs", f"{stage}/fallback.mjs")
        tree.write(f"{stage}/fallback.json", json.dumps(plain))
        run("node", "fallback.mjs", "fallback.json")
    run("npm", "run", "--silent", "check")
    run("npm", "run", "--silent", "build", "--", "--outDir", out, "--emptyOutDir", "--logLevel", "warn")
    print(f"Gallery with {len(shown)} proofs built in {out}")


if __name__ == "__main__":
    try: main()
    except subprocess.CalledProcessError as e: sys.exit(e.returncode)
