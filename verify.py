#!/usr/bin/env python3
"""Verify the paper bundle. The default performs no Lean invocation."""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Optimized Python is not accepted for verification.")

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
V = ROOT / "verification"
ORDER = ("Core", "ClosedWindows", "EmpiricalOrbit", "DirectBC",
         "DirectTopology", "FixedDirac")
PARTS = ("olean", "olean.server", "olean.private", "ir", "ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINT = "KMRR41.FixedDirac.explicit_k_three"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MATHLIB_MANIFEST = "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03"
AUDIT_SHA = "0f263275f619cf9949f62f57aa6abd04305d05f5eff041f7c1cdec697b0cae63"
PAPER_SHA = "842fa1fd009214b830de046ffdfd0254ff99657ee97d4ec2ee39d1525d047b5a"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return path.read_text(encoding="utf-8")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def files():
    seen = set()
    for line in read(ROOT / "SHA256SUMS").splitlines():
        m = re.fullmatch(r"([a-f0-9]{64})  ([A-Za-z0-9_./-]+)", line)
        require(m, "Bad checksum line")
        digest, name = m.groups()
        p = ROOT / name
        require(name not in seen and not Path(name).is_absolute()
                and ".." not in Path(name).parts and p.resolve() == p
                and p.is_file() and sha(p) == digest,
                "File missing, untrusted or modified: " + name)
        seen.add(name)
    needed = {".gitignore", "README.md", "LICENSE", "CITATION.cff", ".zenodo.json", "paper.json",
              "verify.py", "verify.sh", "lean/lakefile.toml", "lean/lake-manifest.json",
              "lean/lean-toolchain", "paper/main.tex", "paper/coverage.tex", "paper/main.pdf"}
    needed.update("lean/" + m + ".lean" for m in ORDER)
    needed.update("verification/" + f for f in (
        "Audit.lean", "audit.txt", "modules.json", "probes.txt", "imports.txt",
        "checks.py", "witness.py", "replay.py", "results.json", "witness.json",
        "replay.json", "README.md"))
    require(needed == seen, "Unexpected manifest entries: " + str(needed ^ seen))
    require(sha(ROOT / "paper/main.pdf") == PAPER_SHA, "PDF digest")
    return len(seen)


def probe_lines(names):
    return "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                   for n in names)


def audit_report(text, names, theorems, probes):
    require(not any(z in text for z in ("warning:", "error:", "sorryAx")),
            "Unexpected diagnostic in consumer output")
    head, sep, _ = text.partition("'" + theorems[0] + "'")
    require(sep, "No theorem reports")
    shown = re.findall(r"(?m)^@?(KMRR41\.[\w.]+)(?=\s|$)", head)
    require(shown == names, "Declaration names or order differ")
    pairs = re.findall(
        r"(?m)^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
        r"does not depend on any axioms)\s*$", text)
    require([k for k, _ in pairs] == theorems, "Missing, repeated or reordered theorem reports")
    counts = collections.Counter()
    for k, value in pairs:
        axioms = {a.strip() for a in value.split(",") if a.strip()}
        require(axioms <= ALLOWED, "Unexpected axiom for " + k)
        require(k not in probes or axioms == ALLOWED, "In-source probe mismatch for " + k)
        counts[tuple(sorted(axioms))] += 1
    require(counts == collections.Counter({
        ("Classical.choice", "Quot.sound", "propext"): 81,
        ("Quot.sound", "propext"): 2, ("propext",): 2, (): 2}),
        "Unexpected axiom distribution")
    sig = head[head.rfind(ENDPOINT):].strip()
    require(sig.startswith(ENDPOINT + " : CompactSpace") and
            all(k in sig for k in ("BorelSpace", "MeasurePreserving", "iteratedRaw",
                                   "probSamples", "progressive")) and "sourceGeneric" not in sig,
            "Unexpected terminal signature")


def inventory():
    graph = json.loads(read(V / "modules.json"))
    require(tuple(graph) == ORDER, "Wrong build order")
    names, theorems, probes, imports, prior = [], [], [], [], set()
    for module, spec in graph.items():
        path = LEAN / (module + ".lean")
        src = read(path)
        require(sha(path) == spec["sha256"], "Source digest: " + module)
        require(not re.search(r"\b(?:sorry|admit|sorryAx|unsafe|axiom)\b", src),
                "Unexpected escape token in " + module)
        direct = re.findall(r"(?m)^(?:public )?import (\S+)$", src)
        require(direct == spec["projectImports"] + spec["externalImports"]
                and set(spec["projectImports"]) <= prior, "Import graph: " + module)
        imports.extend(spec["externalImports"])
        checked = re.findall(r"(?m)^#print axioms (\S+)$", src)
        require(checked == spec["probes"], "Changed probes: " + module)
        probes.extend(checked)
        namespace = re.findall(r"(?m)^namespace (\S+)$", src)
        require(len(namespace) == 1, "Unexpected namespace in " + module)
        for kind, short in re.findall(r"(?m)^(def|abbrev|theorem) (\w+)", src):
            name = namespace[0] + "." + short
            names.append(name)
            if kind == "theorem":
                theorems.append(name)
        prior.add(module)
    require(list(dict.fromkeys(imports)) == read(V / "imports.txt").splitlines(),
            "Changed dependency list")
    require(len(names) == len(set(names)) == 138 and
            len(theorems) == len(set(theorems)) == 87 and
            len(probes) == len(set(probes)) == 18 and set(probes) <= set(theorems),
            "Wrong declaration or probe counts")
    require(read(V / "probes.txt") == probe_lines(probes), "Recorded probe mismatch")
    consumer = read(V / "Audit.lean")
    require(sha(V / "Audit.lean") == AUDIT_SHA and
            consumer.startswith("module\n\nimport FixedDirac\n") and
            re.findall(r"(?m)^#check @(\S+)$", consumer) == names and
            re.findall(r"(?m)^#print axioms (\S+)$", consumer) == theorems,
            "Consumer inventory or import changed")
    src = read(LEAN / "FixedDirac.lean")
    statement = src.split("theorem explicit_k_three :", 1)[1].split(" := by\n", 1)[0]
    require(consumer.rstrip().endswith("example :" + statement + " :=\n  " + ENDPOINT),
            "Terminal check no longer matches the theorem")
    audit_report(read(V / "audit.txt"), names, theorems, probes)
    lock = json.loads(read(LEAN / "lake-manifest.json"))
    packages = lock["packages"]
    require(len(packages) == len({p["name"] for p in packages}) == 9 and
            packages[0]["name"] == "mathlib" and packages[0]["rev"] == MATHLIB and
            all(p["type"] == "git" and re.fullmatch("[a-f0-9]{40}", p["rev"])
                for p in packages), "Require nine exact Git revisions")
    require(read(LEAN / "lean-toolchain").strip() == "leanprover/lean4:v4.33.1" and
            'rev = "' + MATHLIB + '"' in read(LEAN / "lakefile.toml"), "Toolchain pin")
    return graph, names, theorems, probes, packages


def finite():
    replay = runpy.run_path(str(V / "replay.py"))["replay"]
    data = (json.dumps(replay(), sort_keys=True, indent=2) + "\n").encode()
    require(data == (V / "replay.json").read_bytes(), "Exact replay output differs")
    print("PASS: both exact computations, gate laws, and six optimization refusals.")


def command(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True, encoding="utf-8")
    if result.returncode or result.stderr:
        raise SystemExit(f"{args[0]}: exit {result.returncode}\n" +
                         result.stdout + result.stderr)
    return result.stdout


def lean_replay(graph, names, theorems, probes, packages):
    env = dict(os.environ)
    for v in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
              "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        env.pop(v, None)
    env.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
    deps = LEAN / ".lake" / "packages"
    roots = []
    for p in reversed(packages):
        repo = deps / p["name"]
        require((repo / ".git").exists(), "Install dependency first: " + p["name"])
        rev = command(["git", "rev-parse", "HEAD"], repo, env).strip()
        require(rev == p["rev"], "Wrong Git revision: " + p["name"])
        command(["git", "diff", "--quiet", "--no-ext-diff", "HEAD", "--"], repo, env)
        roots.append(repo / ".lake" / "build" / "lib" / "lean")
    require(sha(deps / "mathlib" / "lake-manifest.json") == MATHLIB_MANIFEST,
            "Mathlib dependency manifest changed")
    prefix = Path(command(["lean", "--print-prefix"], LEAN, env).strip()).resolve()
    binary = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    require(binary.is_file(), "Missing compiler in installation prefix")
    require(command([str(binary), "--short-version"], LEAN, env).strip() == "4.33.1"
            and command([str(binary), "--githash"], LEAN, env).strip() == LEAN_COMMIT,
            "Unexpected Lean version or build")
    roots.append(prefix / "lib" / "lean")
    for name in (*ORDER, "Audit"):
        require(not any((p / (name + ".olean")).exists() for p in roots),
                "Project module shadowed: " + name)
    for name in read(V / "imports.txt").splitlines():
        rel = Path(*name.split("."))
        require(all((roots[-2] / (str(rel) + "." + e)).is_file() for e in PARTS),
                "Missing compiled dependency: " + name)
    with tempfile.TemporaryDirectory(prefix="orbit-lean-") as td:
        wd = Path(td).resolve()
        require(all(os.pathsep not in str(p) for p in [wd, *roots]),
                "A directory name contains the search-path separator")
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [wd, *roots])
        flags = [str(binary), "-j1", "-DwarningAsError=true"]
        for module, spec in graph.items():
            src = module + ".lean"
            shutil.copyfile(LEAN / src, wd / src)
            require(sha(wd / src) == spec["sha256"], "Bad source copy")
            log = command([*flags, "-o", module + ".olean", src], wd, env)
            require(log == probe_lines(spec["probes"]), "Probe output: " + module)
            for ext in PARTS:
                obj = wd / (module + "." + ext)
                require(obj.is_file() and obj.stat().st_size > 0,
                        "Missing compiler output: " + obj.name)
            print("PASS:", module, flush=True)
        shutil.copyfile(V / "Audit.lean", wd / "Audit.lean")
        require(sha(wd / "Audit.lean") == AUDIT_SHA, "Bad audit copy")
        report = command([*flags, "Audit.lean"], wd, env)
        audit_report(report, names, theorems, probes)
        require(report == read(V / "audit.txt"), "Consumer transcript differs")
    print("PASS: six freshly compiled modules and the separate consumer; "
          "138 declarations, 87 theorem reports including all 18 in-source probes.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--static", action="store_true", help="checksums and recorded outputs only")
    modes.add_argument("--exact", action="store_true", help="static checks and finite replay (default)")
    modes.add_argument("--lean", action="store_true", help="static checks and fresh Lean replay")
    modes.add_argument("--all", action="store_true", help="all of the above")
    args = p.parse_args()
    count = files()
    cfg = inventory()
    print(f"PASS: {count} checksums and saved proof records (static check only).", flush=True)
    if args.static:
        return
    if not args.lean:
        finite()
    if args.lean or args.all:
        lean_replay(*cfg)


if __name__ == "__main__":
    main()
