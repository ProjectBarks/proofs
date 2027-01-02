#!/usr/bin/env python3
"""Build the site from the proofs in this repository.

  build.py [--out DIR] [--root DIR]

The site goes to site/dist unless --out says otherwise. The front page lists every proof, and each proof also
has a page of its own at <id>/. Proofs with gallery/entry.md are shown as written there. Others get a plain
entry made from site/proofs.json and proof.md."""
import argparse, json, os, re, shutil, subprocess, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, f"{HERE}/explainer")
import embed, tree

TOPIC = {"graph-theory": "Networks", "combinatorics": "Networks", "computer-science": "Networks",
         "information-theory": "Networks", "game-theory": "Networks", "geometry": "Geometry", "topology": "Geometry",
         "algebra": "Algebra and order", "number-theory": "Algebra and order", "logic": "Algebra and order",
         "analysis": "Analysis", "dynamical-systems": "Analysis", "probability": "Analysis",
         "mathematical-physics": "Analysis"}
LEAD = "Open questions in mathematics that we settled, each with a proof checked independently in Lean."
SITE = "https://brandonbarker.me/proofs/"
APP = {"index.html", "package.json", "package-lock.json", "vite.config.js", "scripts", "src", "manim"}
REPO = "https://github.com/ProjectBarks/proofs/tree/main/"


def flat(s):
    """Markdown without headings or fences that the gallery would read as its own structure."""
    s = re.sub(r"<!--[\s\S]*?-->", "", s)
    s = re.sub(r"(?m)^[ \t]*(```|~~~).*$", "", s)
    s = re.sub(r"(?m)^#{1,6}[ \t]+(.*?)[ \t#]*$", lambda m: f"**{m[1].replace('**', '')}**", s)
    return re.sub(r"(?m)^[ \t]*#", r"\\#", s).strip()


def fallback(i, rel, m):
    title = m.get("title") or i
    claim = m.get("claim", "")
    summary = flat(m.get("summary") or "") or title
    claim = flat(claim) or summary
    src, url = m.get("source", ""), m.get("source_url", "")
    if url and url not in src: src = f"{src} [Link]({url})".strip()
    status, before = m.get("status", "likely-new"), m.get("earlier_work", "")
    if status == "previously-solved" and not re.search(r"\]\(https?:", before):
        before = f"{before} [Source]({url or REPO + rel})".strip()
    return {"id": i, "title": title, "status": status, "topic": TOPIC.get(m.get("field")),
            "importance": max(0, min(100, m.get("importance") or 0)), "source": src or "Not recorded",
            "priority": before,
            "checked": m.get("checked_by") or tree.KIND.get(m.get("kind"), "Proof"),
            "summary": summary, "background": flat(m.get("why_it_matters") or ""),
            "question": flat(m.get("question") or ""), "claim": claim}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--out")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    app = f"{root}/site"
    out = os.path.abspath(a.out or f"{app}/dist")
    stage = f"{app}/.work"

    if not os.path.isdir(f"{app}/node_modules"):
        subprocess.run(["npm", "ci", "--no-audit", "--no-fund"], cwd=app, check=True)
    shutil.rmtree(stage, ignore_errors=True)
    shutil.copytree(app, stage, ignore=lambda d, names: [n for n in names if d == app and n not in APP])
    os.symlink(f"{app}/node_modules", f"{stage}/node_modules")
    for sub in ("proofs", "animations", "checks"): os.makedirs(f"{stage}/{sub}", exist_ok=True)

    entries, plain, paper, where, refs, front, days, links = {}, [], False, {}, {}, {}, {}, {}
    for i, m in tree.meta(root).items():
        rel = f"proofs/{m['field']}/{i}"
        d, where[i] = f"{root}/{rel}", REPO + rel
        if m.get("references"): refs[i] = m["references"]
        if m.get("front"): front[i] = m["front"]
        if m.get("published"): days[i] = m["published"]
        if m.get("links"): links[i] = m["links"]
        if i in ("assets", "novel", "rediscovered"): sys.exit(f"{i} cannot be the address of a proof")
        if os.path.isfile(f"{d}/gallery/entry.md"):
            entries[i] = tree.text(f"{d}/gallery/entry.md")
            for sub, f in (("animations", "animation"), ("checks", "checks")):
                if os.path.isfile(f"{d}/gallery/{f}.json"): shutil.copyfile(f"{d}/gallery/{f}.json", f"{stage}/{sub}/{i}.json")
            if os.path.isfile(f"{d}/paper.pdf"):
                os.makedirs(f"{stage}/papers", exist_ok=True); shutil.copyfile(f"{d}/paper.pdf", f"{stage}/papers/{i}.pdf")
        else: plain.append(fallback(i, rel, m) | {"proof": flat(re.sub(r"\A> Written proof\..*\n", "", tree.text(f"{d}/proof.md")))})
        paper |= m.get("kind") == "paper"
    shown = set(entries) | {e["id"] for e in plain}
    for c, f in tree.collections(root).items():
        s = tree.text(f"{root}/{f}")
        if set(tree.list_of(tree.front(s)[0], "combines")) <= set(entries): entries[c] = s
    for i, s in entries.items(): tree.write(f"{stage}/proofs/{i}.md", tree.unlink(s, shown | set(entries)))
    tree.write(f"{stage}/pages.json", json.dumps({"site": SITE, "files": where, "references": refs, "front": front, "published": days, "links": links}))

    if paper:  # the stock sentence promises a Lean proof for every entry
        p = f"{stage}/scripts/page.mjs"
        tree.write(p, tree.text(p).replace(LEAD, "Open questions in mathematics that we settled. The page of each entry says how its proof was checked."))
    run = lambda *cmd: subprocess.run(cmd, cwd=stage, check=True)
    # GitHub's runners come without TeX, which typesets the PDFs.
    if os.environ.get("GITHUB_ACTIONS") and not shutil.which("pdflatex"):
        run("sudo", "apt-get", "update", "-q")
        run("sudo", "apt-get", "install", "-y", "-q", "--no-install-recommends",
            "texlive-latex-base", "texlive-latex-recommended", "texlive-fonts-recommended", "lmodern")
    if plain:
        tree.write(f"{stage}/fallback.json", json.dumps(plain))
        run("node", "scripts/fallback.mjs", "fallback.json")
    embed.stage(root, stage)
    run("npm", "run", "--silent", "check")
    run("npm", "run", "--silent", "build", "--", "--outDir", out, "--emptyOutDir", "--logLevel", "warn")
    embed.site(root, out)
    print(f"Site with {len(shown)} proofs built in {out}")


if __name__ == "__main__":
    try: main()
    except subprocess.CalledProcessError as e: sys.exit(e.returncode)
