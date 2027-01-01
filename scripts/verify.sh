#!/usr/bin/env bash
# Rebuilds the proof and checks it against the separately stated target.
#   scripts/verify.sh          build, match statements, allow only standard axioms, replay through Lean's kernel and con-ron
#   scripts/verify.sh --full   replay through every kernel bundled with Lean (lake comparator --paranoid)
# Requires Linux, bubblewrap, elan and python3.
set -euo pipefail
cd "$(dirname "$0")/.."

want=$(cat lean-toolchain)
have="leanprover/lean4:v$(lean --version | sed -E 's/.*version ([^ ,]+).*/\1/')"
[ "$want" = "$have" ] || { echo "toolchain mismatch: want $want, have $have" >&2; exit 1; }

# Every dependency must sit at the commit pinned in lake-manifest.json.
pins() {
  python3 - <<'PY'
import json, subprocess, sys
for p in json.load(open("lake-manifest.json"))["packages"]:
    got = subprocess.run(["git", "-C", f".lake/packages/{p['name']}", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if got != p["rev"]: sys.exit(f"{p['name']} is at {got or 'nothing'}, pinned {p['rev']}")
print("dependencies match lake-manifest.json")
PY
}

lake exe cache get
pins
lake build

mkdir -p .lake/verify
bin="$(lean --print-prefix)/bin"
for cfg in comparator*.json; do
  use=.lake/verify/$cfg
  # comparator.json holds only the keys Palomar accepts. The independent con-ron kernel
  # bundled with the pinned toolchain is added here, in a generated copy.
  python3 - "$cfg" "$use" "$bin" "${1:-}" <<'PY'
import json, os, sys
src, dst, bin, mode = sys.argv[1:]
c = json.load(open(src))
extra = set(c) - {"challenge_module", "solution_module", "theorem_names", "permitted_axioms", "definition_names"}
if extra: sys.exit(f"{src}: unsupported keys {sorted(extra)}")
if mode != "--full":
    kernel = os.path.join(bin, "con-ron")
    if not os.access(kernel, os.X_OK): sys.exit(f"the toolchain does not bundle {kernel}")
    c["external_kernels"] = {"con-ron": [kernel, "--verified"]}
json.dump(c, open(dst, "w"))
PY
  extra=(); [ "${1:-}" = "--full" ] && extra=(--paranoid)
  lake comparator --config "$use" "${extra[@]}" 2>&1 | tee .lake/verify/log
  grep -q "Your solution is okay!" .lake/verify/log || { echo "$cfg: comparator did not accept" >&2; exit 1; }
done
pins
echo "VERIFIED"
