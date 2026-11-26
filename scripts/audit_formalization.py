"""Replay the sealed project with cached Mathlib and inspect every advertised statement."""

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
WORDS = ("sorry", "sorryAx", "admit", "axiom", "native_decide", "unsafe", "skipKernelTC")
TOKEN = re.compile(rb"(?<![A-Za-z0-9_])(" + b"|".join(w.encode() for w in WORDS) + rb")(?![A-Za-z0-9_])")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
DECL = re.compile(r"^theorem (\w+) :\s*(.*?) := by sorry[ \t]*$", re.M | re.S)
CACHE = Path.home()/".cache"/"digit-sum-lean-build"


def run(args, cwd=None, quiet=False):
    proc = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          encoding="utf-8", errors="replace")
    if proc.returncode or not quiet:
        print(proc.stdout.rstrip(), flush=True)
    if proc.returncode:
        raise RuntimeError(f"Exit {proc.returncode} from {args[0:3]}")
    return proc.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def examine(report):
    base = ROOT/"lean"
    config = json.loads((base/"comparator.json").read_text())
    assert config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
    assert config["definition_names"] == [] and set(config["permitted_axioms"]) == ALLOW
    spec = (base/"Challenge.lean").read_text(encoding="utf-8")
    declarations = DECL.findall(spec)
    assert DECL.sub("", spec).strip() == "import Mathlib"
    assert [n for n, _ in declarations] == config["theorem_names"]
    assert len(set(config["theorem_names"])) == len(declarations) > 0
    files = [base/"Solution.lean", *sorted((base/"DigitSumPowers").rglob("*.lean"))]
    visited = set()

    def visit(path):
        if path in visited:
            return
        visited.add(path)
        for mod in re.findall(r"^(?:public )?import (\S+)\s*$", path.read_text(encoding="utf-8"), re.M):
            if mod.split(".")[0] == "Mathlib":
                continue
            target = base.joinpath(*mod.split(".")).with_suffix(".lean")
            assert target in files, f"Unexpected project import {mod}"
            visit(target)
    visit(files[0])
    assert visited == set(files)
    hits = Counter()
    for path in files:
        data = path.read_bytes()
        hits.update(t.decode() for t in TOKEN.findall(data))
        assert not re.search(rb"\bdecide\s+\+native\b", data), str(path)
    report["proof_source_sha256"] = {p.relative_to(ROOT).as_posix(): digest(p) for p in files}
    report["challenge_sha256"] = digest(base/"Challenge.lean")
    report["forbidden_words"] = {w: hits[w] for w in WORDS}
    assert not hits, dict(hits)
    # The decimal integers in Lean must be the exact integers in the published certificate.
    lean_rows = re.findall(r"^  \| (\d+) => \((\d+), (\d+)\)$",
                           (base/"DigitSumPowers/TernarySeeds.lean").read_text(), re.M)
    seeds = json.loads((ROOT/"outputs/hls_q3_seeds.json").read_text())["seeds"]
    assert [tuple(map(int, row)) for row in lean_rows] == [(r["k"],r["u"],r["v"]) for r in seeds]
    report["ternary_seed_count"] = len(seeds)
    return declarations


def package_cache():
    base = ROOT/"lean"
    prepared = CACHE/"replay"
    for parent in (prepared, base):
        packages = parent/".lake/packages"
        if (packages/"mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
            break
    else:
        prepared.mkdir(parents=True, exist_ok=True)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copy2(base/name, prepared/name)
        run(["lake", "exe", "cache", "get"], prepared)
        packages = prepared/".lake/packages"
    manifest = json.loads((base/"lake-manifest.json").read_text())
    for package in manifest["packages"]:
        actual = run(["git", "rev-parse", "HEAD"], packages/package["name"], True).strip()
        assert actual == package["rev"], f"{package['name']}: {actual}"
    return packages


def upstream(packages, report):
    root = CACHE/"formal-conjectures"
    if not (root/".git").is_dir():
        root.mkdir(parents=True, exist_ok=True)
        run(["git", "init", "-q"], root)
    if subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=root, capture_output=True).returncode:
        run(["git", "fetch", "--depth=1", "https://github.com/google-deepmind/formal-conjectures.git",
             FC_REV], root)
        run(["git", "checkout", "--detach", FC_REV], root)
    assert run(["git", "rev-parse", "HEAD"], root, True).strip() == FC_REV
    assert not run(["git", "status", "--porcelain", "--untracked-files=no"], root, True).strip()
    (root/".lake").mkdir(exist_ok=True)
    share = root/".lake/packages"
    if not share.exists():
        share.symlink_to(packages, target_is_directory=True)
    run(["lake", "build", "FormalConjecturesUtil"], root, True)
    directory = ROOT/"ecosystem/formal_conjectures_drafts"
    drafts = sorted(directory.glob("*.lean"))
    assert {p.stem for p in drafts} == {"Arxiv_2203_05451", "OEIS_133509"}
    results = {}
    for path in drafts:
        msg = run(["lake", "env", "lean", "-R", str(directory), str(path)], root, True)
        results[path.name] = {"typechecked": True, "sha256": digest(path),
                              "statement_placeholders": len(re.findall(r"\bsorry\b", path.read_text()))}
        if "error:" in msg:
            raise RuntimeError(msg)
    report["upstream"] = {"repository": "google-deepmind/formal-conjectures", "commit": FC_REV,
                          "drafts": results}


def audit():
    report = {"timestamp_utc": datetime.now(timezone.utc).isoformat(),
              "environment": platform.platform(), "passed": False}
    outfile = ROOT/"outputs/audit_report.json"
    try:
        declarations = examine(report)
        packages = package_cache()
        CACHE.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="proof-", dir=CACHE) as tmp:
            fresh = Path(tmp)
            shutil.copytree(ROOT/"lean", fresh, dirs_exist_ok=True,
                            ignore=shutil.ignore_patterns(".lake", ".git"))
            (fresh/".lake").mkdir()
            (fresh/".lake/packages").symlink_to(packages, target_is_directory=True)
            report["toolchain"] = run(["lean", "--version"], fresh, True).strip()
            lock = json.loads((fresh/"lake-manifest.json").read_text())
            report["mathlib_commit"] = next(p["rev"] for p in lock["packages"] if p["name"]=="mathlib")
            start = time.perf_counter()
            run(["lake", "build"], fresh)
            elapsed = time.perf_counter()-start
            report["project_build"] = {"seconds": round(elapsed, 3), "limit_seconds": 60,
                                       "fresh_project": True, "cached_dependencies": True}
            replay = run(["lake", "env", "leanchecker", "--verbose", "DigitSumPowers", "Solution"],
                         fresh, True)
            modules = sorted(re.findall(r"^replaying (\S+)$", replay, re.M))
            expected = sorted(Path(p).relative_to("lean").with_suffix("").as_posix().replace("/", ".")
                              for p in report["proof_source_sha256"])
            assert modules == expected, (modules, expected)
            report["kernel_replayed_modules"] = modules
            consumer = fresh/"Consumer.lean"
            consumer.write_text("import Mathlib\nimport Solution\n\n" +
                                "\n\n".join(f"example : {ty} := @{name}" for name, ty in declarations) +
                                "\n\n" + "\n".join(f"#print axioms {n}" for n, _ in declarations)+"\n")
            messages = run(["lake", "env", "lean", str(consumer)], fresh, True)
            axioms = {}
            for name, _ in declarations:
                m = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", messages)
                if m:
                    used = {a.strip() for a in m[1].split(",") if a.strip()}
                elif f"'{name}' does not depend on any axioms" in messages:
                    used = set()
                else:
                    raise ValueError(f"Missing kernel dependency output for {name}: {messages[:1200]}")
                assert used <= ALLOW, (name, used)
                axioms[name] = sorted(used)
            report["consumer_examples_checked"] = len(declarations)
            report["axioms_by_theorem"] = axioms
            report["permitted_axioms"] = sorted(ALLOW)
        upstream(packages, report)
        assert elapsed < 60, f"Project rebuild took {elapsed:.3f} s"
        report["passed"] = True
    except Exception as err:
        report["error"] = str(err)
        raise
    finally:
        outfile.parent.mkdir(exist_ok=True)
        temp = outfile.with_suffix(".tmp")
        temp.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
        temp.replace(outfile)
    print("Proof-source word counts: " + ", ".join(f"{w}={report['forbidden_words'][w]}" for w in WORDS))
    print(f"{len(declarations)} signatures and axiom lists verified; all 7 word counts zero; "
          f"fresh project build {elapsed:.3f} s; 2 upstream drafts typechecked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    if not __debug__:
        parser.error("This audit requires Python assertions enabled")
    if os.name == "nt":
        linux = subprocess.check_output(["wsl.exe", "-d", "Ubuntu-22.04", "--exec",
                                         "wslpath", "-a", str(Path(__file__).resolve())],
                                        encoding="utf-8").strip()
        # The worker uses only the Python standard library and runs Lake on ext4.
        sys.exit(subprocess.call(["wsl.exe", "-d", "Ubuntu-22.04", "--exec", "python3", linux]))
    os.environ["PATH"] = str(Path.home()/".elan/bin") + os.pathsep + os.environ["PATH"]
    import fcntl
    CACHE.mkdir(parents=True, exist_ok=True)
    with (CACHE/"replay.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        audit()


if __name__ == "__main__":
    main()
