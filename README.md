# Proofs

Proofs of open questions in mathematics. **[Browse the gallery](https://projectbarks.github.io/proofs/)**

## Geometry

| Proof | Kind | Status | Gallery |
|---|---|---|---|
| [Every ranking of distances, in one dimension less](proofs/geometry/ranked-distances/) | Lean proof | Likely new | [View](https://projectbarks.github.io/proofs/ranked-distances/) |
## About this repository

Each proof has a folder `proofs/<field>/<proof>/` with a README, the written proof (`proof.md`), the Lean proof (`lean/`), the gallery entry (`gallery/`) and any scripts the proof cites (`code/`).

`site/` holds the generator of the gallery and the Lean checker. The gallery is built on each change and published with GitHub Pages. To build it yourself, with Python 3.10+ and Node 22+:

```
python3 site/build.py
python3 -m http.server -d site/dist 8000    # open http://localhost:8000
```

Each Lean proof must prove or refute exactly its pinned statement, using only Lean's standard axioms. `python3 site/lean_check.py run` builds the proofs that have no recorded pass.
