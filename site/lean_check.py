#!/usr/bin/env python3
"""Check the Lean proofs of this repository. A proof that already passed with the same statement, source and
toolchain is skipped, so only new or changed proofs are built.

  lean_check.py plan [ID...]     list the proofs that need building
  lean_check.py run [ID...]      build and check them; exit 1 if one fails
  lean_check.py record           copy passes from the local cache into site/lean/validated.json

Options: --root DIR (repository), --cache DIR (local passes, default site/.lean-cache), --force (ignore every pass).
LEAN_HOME names the workspace that site/lean/setup.sh prepares (default /tmp/leanprobe)."""
import argparse, json, os, re, shutil, subprocess, sys, uuid

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tree

PINS = tree.read(os.path.join(HERE, "lean", "toolchain.json"))
HOME = os.environ.get("LEAN_HOME", "/tmp/leanprobe")
FC = os.path.join(HOME, "fc")
ENV = dict(os.environ, ELAN_HOME=f"{HOME}/elan", PATH=f"{HOME}/elan/bin:" + os.environ.get("PATH", ""))
RECORDS = "site/lean/validated.json"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEAVY = 5_000_000  # bytes of source beyond which a build needs far more memory than a hosted runner has
LIBS = r"(Mathlib|FormalConjectures|FormalConjecturesUtil|FormalConjecturesForMathlib|Batteries|Std|Init|Aesop|Qq|Plausible|TauCeti)(\.|$)"
BANNED = re.compile("|".join(f"(?:{b})" for b in (
    r"\bsorry\b", r"\badmit\b", r"\bsorryAx\b", r"\baxiom\b", r"native_decide", r"\bbv_decide\b",
    r"ofReduceBool", r"ofReduceNat", r"trustCompiler", r"\bunsafe\b", r"implemented_by", r"@\[\s*extern",
    r"\bextern\b", r"skipKernelTC", r"\brun_cmd\b", r"\brun_tac\b", r"\brun_elab\b", r"\brun_meta\b",
    r"#eval", r"#exit", r"\binitialize\b", r"builtin_initialize", r"\belab\b", r"\belab_rules\b",
    r"\bmacro\b", r"\bmacro_rules\b", r"\bsyntax\b", r"\bnotation\b", r"\binfix[lr]?\b",
    r"\bprefix\b\s*:", r"\bpostfix\b", r"\bopaque\b", r"\bLean\.(Elab|Meta|Environment|Kernel)",
    r"\bopen\s+Lean\b", r"\bIO\.", r"\baddDecl", r"\bPSCheck\b", r"set_option\s+debug",
    r"\binclude_str\b", r"csimp", r"\bpartial\s+def\b", r"@\[\s*(init|export|command_code_action)",
    r"\bdecide\s*\+native",)))
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)
TOKEN = re.compile(r"/-|--")
PROBE = """import Lean
import %(module)s

open Lean Meta in
run_meta do
  let env ← getEnv
  let stmtName := %(stmt)s
  let proofName := %(proof)s
  let some s := env.find? stmtName | throwError "statement {stmtName} not found"
  let some p := env.find? proofName | throwError "proof {proofName} not found"
  let some idx := env.getModuleIdxFor? stmtName | throwError "statement is not imported"
  let modName := env.header.moduleNames[idx.toNat]!
  unless modName == %(home)s do
    throwError "statement comes from {modName}"
  unless s.levelParams.length == p.levelParams.length do
    throwError "the proof has different universe parameters"
  let ptype := p.instantiateTypeLevelParams (s.levelParams.map Level.param)
  let goal := if %(negate)s then mkNot s.type else s.type
  unless (← isDefEq ptype goal) do
    throwError "the proof's type is not the pinned statement"
  logInfo "statement matches"

#print axioms _root_.%(name)s
"""


class Fail(Exception):
    def __init__(self, why, log=""): super().__init__(why); self.log = log


def spans(s):
    """(start, end, is_comment) pieces of Lean source."""
    i, start = 0, 0
    while (m := TOKEN.search(s, i)):
        if m.start() > start: yield start, m.start(), False
        if m[0] == "--":
            j = s.find("\n", m.end()); j = len(s) if j < 0 else j
        elif m[0] == "/-":
            j, depth = m.end(), 1
            while depth and j < len(s):
                a, b = s.find("/-", j), s.find("-/", j)
                if b < 0: j = len(s); break
                if 0 <= a < b: depth += 1; j = a + 2
                else: depth -= 1; j = b + 2
        yield m.start(), j, True
        i = start = j
    if start < len(s): yield start, len(s), False


def strip(s): return "".join(" " if c else s[a:b] for a, b, c in spans(s))


def parts(name): return [x.strip("«»") for x in re.findall(r"«[^»]*»|[^.]+", name)]


def literal(name):
    e = "Name.anonymous"
    for x in parts(name): e = f"Name.str ({e}) {json.dumps(x, ensure_ascii=False)}"
    return f"({e})"


def key(spec, statement, solution):
    """Identity of one checked result."""
    pins = [PINS[k] for k in ("lean", "repo", "commit", "checker")]
    return tree.sha(json.dumps([pins, spec["module"], spec["decl"], statement, solution, spec["mode"]]).encode())


def unit(d):
    """What identifies the Lean proof in folder d."""
    spec = tree.read(f"{d}/spec.json")
    if not isinstance(spec, dict) or not all(isinstance(spec.get(k), str) for k in ("module", "decl", "sha256", "mode")):
        raise Fail("spec.json needs module, decl, sha256 and mode")
    if spec["mode"] not in ("prove", "disprove"): raise Fail("mode must be prove or disprove")
    if any(p in ("", "..") or "/" in p for p in parts(spec["module"])): raise Fail("bad module name")
    ch, sol = f"{d}/Challenge.lean", f"{d}/Solution.lean"
    if not os.path.isfile(sol): raise Fail("Solution.lean is missing")
    if not re.match(r"(PS|FormalConjectures)\.", spec["module"]): raise Fail("module must be under PS or FormalConjectures")
    if os.path.isfile(ch):
        if tree.fsha(ch) != spec["sha256"]: raise Fail("Challenge.lean does not match sha256 in spec.json")
    elif spec["module"].startswith("PS."): raise Fail("Challenge.lean is missing")
    return spec, key(spec, spec["sha256"], tree.fsha(sol))


def run(cmd, t=1800):
    try:
        p = subprocess.run(cmd, cwd=FC, env=ENV, capture_output=True, text=True, timeout=t)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired: return 124, f"timed out after {t}s"


def build(mod, what, t=1800):
    rc, log = run(["lake", "build", mod], t)
    if rc: raise Fail(f"{what} does not build", log[-3000:])


def check(d, spec):
    src = tree.text(f"{d}/Solution.lean")
    code = strip(src)
    if m := BANNED.search(code): raise Fail(f"banned construct `{m[0]}`")
    for imp in IMPORT.findall(code):
        if imp != spec["module"] and not re.match(LIBS, imp): raise Fail(f"disallowed import {imp}")
    ch = f"{d}/Challenge.lean"
    lf = f"{FC}/lakefile.toml"
    if 'name = "PS"' not in tree.text(lf):
        with open(lf, "a") as f: f.write('\n[[lean_lib]]\nname = "PS"\nglobs = ["PS.+"]\n')
    dst = os.path.join(FC, *parts(spec["module"])) + ".lean"
    if os.path.isfile(ch):
        os.makedirs(os.path.dirname(dst), exist_ok=True); shutil.copyfile(ch, dst)
    else: run(["git", "checkout", "-q", "--", os.path.relpath(dst, FC)])
    if not os.path.isfile(dst) or tree.fsha(dst) != spec["sha256"]: raise Fail("the statement does not match sha256 in spec.json")
    tag = "R" + uuid.uuid4().hex[:10]
    w = f"{FC}/PS/{tag}"; os.makedirs(w)
    try:
        shutil.copyfile(f"{d}/Solution.lean", f"{w}/Sol.lean")
        neg = spec["mode"] == "disprove"
        name = f"OpenMath.{spec['decl']}.{'refuted' if neg else 'solved'}"
        with open(f"{w}/Chk.lean", "w") as f:
            f.write(PROBE % dict(module=f"PS.{tag}.Sol", stmt=literal(spec["decl"]), proof=literal(name),
                                 home=literal(spec["module"]), negate="true" if neg else "false", name=name))
        build(spec["module"], "the statement")
        build(f"PS.{tag}.Sol", "the proof", 7200)
        rc, log = run(["lake", "env", "lean", f"{w}/Chk.lean"])
        if rc or "statement matches" not in log: raise Fail("the proof does not match the statement", log[-3000:])
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", log)
        if m: ax = sorted(a.strip() for a in m[1].split(",") if a.strip())
        elif "does not depend on any axioms" in log: ax = []
        else: raise Fail("no axiom report", log[-2000:])
        if set(ax) - AXIOMS: raise Fail(f"disallowed axioms {sorted(set(ax) - AXIOMS)}")
        rc, log = run(["lake", "env", "leanchecker", f"PS.{tag}.Sol"], 3600)
        if rc: raise Fail("kernel replay failed", log[-2000:])
        return {"verdict": "pass", "axioms": ax, "by": "lean_check.py"}
    finally:
        shutil.rmtree(w, ignore_errors=True)
        for sub in ("lib/lean", "ir"): shutil.rmtree(f"{FC}/.lake/build/{sub}/PS/{tag}", ignore_errors=True)


def records(root, cache):
    R = dict(tree.read(f"{root}/{RECORDS}", {}) or {})
    if os.path.isdir(cache):
        for f in os.listdir(cache):
            if f.endswith(".json") and (r := tree.read(f"{cache}/{f}")): R.setdefault(f[:-5], r)
    return R


def save(root, R):
    """Keep the passes of the proofs now in the tree."""
    keep = {}
    for d in tree.proofs(root).values():
        for u in tree.units(f"{root}/{d}"):
            try: k = unit(f"{root}/{d}/{u}")[1]
            except Fail: continue
            if (R.get(k) or {}).get("verdict") == "pass": keep[k] = R[k]
    tree.write(f"{root}/{RECORDS}", json.dumps(keep, indent=1, sort_keys=True) + "\n")
    return len(keep)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["plan", "run", "record"])
    ap.add_argument("ids", nargs="*")
    ap.add_argument("--root", default=os.path.dirname(HERE))
    ap.add_argument("--cache")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--heavy", action="store_true", help="also build proofs over 5 MB")
    a = ap.parse_args()
    root = os.path.abspath(a.root); cache = a.cache or f"{root}/site/.lean-cache"
    R = records(root, cache)
    if a.cmd == "record": print(f"{save(root, R)} passes recorded in {RECORDS}"); return 0
    P = tree.proofs(root)
    if unknown := set(a.ids) - set(P): sys.exit(f"unknown proof: {', '.join(sorted(unknown))}")
    todo, cached, failed = [], 0, 0
    for i, d in P.items():
        if a.ids and i not in a.ids: continue
        for u in tree.units(f"{root}/{d}"):
            name = i if u == "lean" else f"{i}/{os.path.basename(u)}"
            try: spec, k = unit(f"{root}/{d}/{u}")
            except Fail as e: print(f"FAIL    {name}: {e}"); failed += 1; continue
            if not a.force and (R.get(k) or {}).get("verdict") == "pass": cached += 1
            else: todo.append((name, f"{root}/{d}/{u}", spec, k))
    print(f"{cached} unchanged and already checked, {len(todo)} to build")
    if a.cmd == "plan":
        for name, *_ in todo: print(f"BUILD   {name}")
        if out := os.environ.get("GITHUB_OUTPUT"):
            with open(out, "a") as f: f.write(f"count={len(todo)}\n")
        return 1 if failed else 0
    if todo and not os.path.isfile(f"{FC}/.cache_ok"):
        subprocess.run(["bash", os.path.join(HERE, "lean", "setup.sh")], check=True)
    built = 0
    for name, d, spec, k in todo:
        try:
            if os.path.getsize(f"{d}/Solution.lean") > HEAVY and not a.heavy:
                raise Fail("over 5 MB; check it on a large machine with --heavy, then run `lean_check.py record`")
            print(f"BUILD   {name}", flush=True); built += 1
            r = check(d, spec)
            tree.write(f"{cache}/{k}.json", tree.dump(r))
            print(f"PASS    {name} ({spec['mode']}; axioms: {', '.join(r['axioms']) or 'none'})", flush=True)
        except Fail as e:
            failed += 1; print(f"FAIL    {name}: {e}\n{e.log}".rstrip(), flush=True)
    print(f"{built} built, {cached} skipped from cache, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__": sys.exit(main())
