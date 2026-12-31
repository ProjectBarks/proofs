# Proofs

Proofs of open questions in mathematics.

**[Browse the gallery](https://projectbarks.github.io/proofs/)** · [Browse the files](proofs/README.md)

## Layout

Proofs are grouped by field, as `proofs/<field>/<id>/`. A proof's folder holds some of these files:

```
README.md        summary and links
meta.json        title, field, status, importance, source
claim.md         the claim
proof.md         the written proof
lean/            Challenge.lean (statement), Solution.lean (proof), spec.json (target and direction)
  companions/    further Lean proofs that belong to the same result
gallery/         the gallery entry, its animation and how the result was checked
```

`collections/<id>/` groups related proofs that the gallery shows together.

## Gallery

```
python3 tools/gallery.py                     # needs Python 3.10+ and Node 22+
python3 -m http.server -d .site/dist 8000    # open http://localhost:8000
```

`tools/gallery.py` builds the site from the proofs in this repository, using the app in `gallery/`. The Gallery workflow deploys it to GitHub Pages on each change. Pages must be set to deploy from GitHub Actions (Settings → Pages → Source).

## Lean checks

```
python3 tools/lean_check.py plan     # which proofs need building
python3 tools/lean_check.py run      # build and check only those
```

Each Lean proof must prove or refute exactly the pinned statement and use only Lean's standard axioms. A pass is remembered by the hash of the statement, the proof and the pinned toolchain in `lean-cache/validated.json` and the Actions cache, so only new or changed proofs are built.
