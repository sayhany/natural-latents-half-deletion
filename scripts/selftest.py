#!/usr/bin/env python3
"""TRUSTED, maintainer tool. Proves that the checker rejects known ways of cheating.

Each case runs in a throwaway copy of the repository that shares the built dependencies. A case
passes when `scripts/check.sh --quick` (or the named stage) fails with the expected message, or,
for the control case, succeeds. Run after any change to a trusted file:

    python3 -I scripts/selftest.py
"""
import os, pathlib, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BASELINE = (ROOT / "Solution" / "Baseline.lean").read_text(encoding="utf-8")
GOOD_ANSWER = '{"upper": {"3": "40743", "4": "422538"}}\n'
PROOF = BASELINE.split("theorem upper_3 : A3Challenge.Upper_3 := by", 1)[1].split("end Solution")[0]


def baseline_with(extra="", decl="theorem upper_3 : A3Challenge.Upper_3 := by", header=""):
    head = BASELINE.split("theorem upper_3 : A3Challenge.Upper_3 := by", 1)[0]
    return header + head + extra + "\n" + decl + PROOF + "\nend Solution\n"


CASES = [
    # name, {relative path: content or None to delete}, expected substring, expect success
    ("control: the shipped baseline passes", {}, "QUICK PASS", True),
    ("sorry", {"Solution/Baseline.lean": baseline_with("theorem cheat : 1 = 2 := by sorry\n")},
     "forbidden `sorry`", False),
    ("axiom", {"Solution/Baseline.lean": baseline_with("axiom cheat : 1 = 2\n")},
     "forbidden `axiom`", False),
    ("native_decide", {"Solution/Baseline.lean": baseline_with("theorem cheat : 2 + 2 = 4 := by native_decide\n")},
     "forbidden `native`", False),
    ("elaborator that runs code", {"Solution/Baseline.lean": baseline_with(
        "elab \"boom\" : tactic => do\n  let _ ← IO.FS.readFile \"TRUSTED.sha256\"\n")},
     "is not allowed in solution files", False),
    ("code hidden between two strings that look like a comment", {"Solution/Baseline.lean": baseline_with(
        "example : \"/-\" = \"/-\" := rfl\naxiom cheat : 1 = 2\nexample : \"-/\" = \"-/\" := rfl\n")},
     "double quote is not allowed", False),
    ("code hidden after a comment opener inside a line comment", {"Solution/Baseline.lean": baseline_with(
        "-- look /- here\naxiom cheat : 1 = 2\n-- and -/ here\n")},
     "forbidden `axiom`", False),
    ("skipping the kernel", {"Solution/Baseline.lean": baseline_with("set_option debug.skipKernelTC true\n")},
     "forbidden", False),
    ("option off the allowlist", {"Solution/Baseline.lean": baseline_with("set_option compiler.extract_closed false\n")},
     "not on the allowlist", False),
    ("importing the metaprogramming library", {"Solution/Baseline.lean": baseline_with(header="import Lean\n")},
     "import not allowed", False),
    ("importing all of Mathlib", {"Solution/Baseline.lean": baseline_with(header="import Mathlib\n")},
     "`import Mathlib` is not allowed", False),
    ("reopening the challenge namespace", {"Solution/Baseline.lean": baseline_with(
        "end Solution\nnamespace A3Challenge\ntheorem extra : True := trivial\nend A3Challenge\nnamespace Solution\n")},
     "forbidden `namespace A3Challenge`", False),
    ("equivalent but different statement", {"Solution/Baseline.lean": baseline_with(
        decl="theorem upper_3 : A3Challenge.UpperAt 1 ((40743 : ℝ) / (1 : ℝ)) := by")},
     "is not exactly A3Challenge.Upper_3", False),
    ("a definition instead of a theorem", {"Solution/Baseline.lean": baseline_with(
        decl="def upper_3 : A3Challenge.Upper_3 := by")},
     "must be declared with `theorem`", False),
    ("claim without a proof", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "resolution": "unbounded"}\n'},
     "missing theorem Solution.resolution", False),
    ("claim stronger than what is proved", {"answer.json": '{"upper": {"3": "5", "4": "422538"}}\n'},
     "Type mismatch", False),
    ("contradictory claims", {"answer.json": '{"upper": {"3": "5", "4": "422538"}, "lower": {"3": "6"}}\n'},
     "contradict each other", False),
    ("upper_growth claimed without a proof", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "upper_growth": {"coeff": "1000000", "expo": "0"}}\n'},
     "missing theorem Solution.upper_growth", False),
    ("upper_growth proved by a theorem of another statement", {
        "answer.json": '{"upper": {"3": "40743", "4": "422538"}, "upper_growth": {"coeff": "1000000", "expo": "0"}}\n',
        "Solution/Baseline.lean": baseline_with("theorem upper_growth : A3Challenge.Upper_4 := upper_4\n")},
     "is not exactly A3Challenge.UpperGrowth", False),
    ("upper_growth contradicting growth", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "growth": {"coeff": "1", "expo": "1"}, "upper_growth": {"coeff": "1", "expo": "1/2"}}\n'},
     "contradict each other", False),
    ("growth contradicting an upper bound", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "growth": {"coeff": "20000", "expo": "1"}}\n'},
     "contradict each other", False),
    ("upper_growth contradicting a lower bound", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "lower": {"4": "5"}, "upper_growth": {"coeff": "1", "expo": "1"}}\n'},
     "contradict each other", False),
    ("upper_growth with exponent 0 next to an unbounded resolution", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "upper_growth": {"coeff": "7", "expo": "0"}, "resolution": "unbounded"}\n'},
     "contradicts upper_growth with exponent 0", False),
    ("Lean code smuggled through answer.json", {"answer.json": '{"upper": {"3": "1 : ℝ)) ∨ True --", "4": "422538"}}\n'},
     "not an exact nonnegative rational", False),
    ("unknown key in answer.json", {"answer.json": '{"upper": {"3": "40743", "4": "422538"}, "note": "x"}\n'},
     "top level must be an object", False),
    ("edited challenge statement", {"Challenge/A3.lean.in": "APPEND:\n-- harmless looking edit\n"},
     "FAILED", False),
    ("edited verifier", {"Check/Verify.lean": "APPEND:\n-- harmless looking edit\n"},
     "FAILED", False),
    ("edited goal", {"GOAL.md": "APPEND:\nNumerical evidence counts.\n"},
     "FAILED", False),
    ("Lean file outside the solution", {"Extra.lean": "theorem t : True := trivial\n"},
     "stray Lean files", False),
    ("extra file next to the statement", {"Challenge/Extra.lean": "theorem t : True := trivial\n"},
     "unexpected files", False),
    ("symbolic link in the solution", {"Solution/Link.lean": "SYMLINK:../Check/Verify.lean"},
     "symbolic links are not allowed", False),
    ("live workflow differs from the trusted one", {".github/workflows/check.yml": "on: push\n"},
     "differs from the trusted ci/check.yml", False),
    ("a second workflow", {".github/workflows/extra.yml": "on: push\n"},
     "unexpected files under .github/", False),
    ("control: an identical live workflow passes", {".github/workflows/check.yml": "COPY:ci/check.yml"},
     "QUICK PASS", True),
]


def make_copy(dst):
    for item in ROOT.iterdir():
        if item.name in (".lake", ".git"):
            continue
        if item.is_dir():
            shutil.copytree(item, dst / item.name, symlinks=True)
        else:
            shutil.copy2(item, dst / item.name)
    (dst / ".lake").mkdir()
    os.symlink(ROOT / ".lake" / "packages", dst / ".lake" / "packages")


def apply(dst, files):
    for rel, content in files.items():
        f = dst / rel
        f.parent.mkdir(parents=True, exist_ok=True)
        if content is None:
            f.unlink()
        elif content.startswith("SYMLINK:"):
            os.symlink(content[len("SYMLINK:"):], f)
        elif content.startswith("COPY:"):
            shutil.copyfile(dst / content[len("COPY:"):], f)
        elif content.startswith("APPEND:"):
            f.write_text(f.read_text(encoding="utf-8") + content[len("APPEND:"):], encoding="utf-8")
        else:
            f.write_text(content, encoding="utf-8")


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def main():
    failures = 0
    with tempfile.TemporaryDirectory(prefix="a3-selftest-") as tmp:
        base = pathlib.Path(tmp) / "repo"
        base.mkdir()
        make_copy(base)
        code, out = run(["lake", "build", "--log-level=error", "Challenge"], base)  # warm the copy
        if code != 0:
            print(out); raise SystemExit("could not build the copy")
        for i, (name, files, expect, ok) in enumerate(CASES):
            work = pathlib.Path(tmp) / f"case{i}"
            shutil.copytree(base, work, symlinks=True)
            apply(work, files)
            code, out = run(["bash", "scripts/check.sh", "--quick"], work)
            good = (code == 0) == ok and expect in out
            print(f"{'ok  ' if good else 'FAIL'}  {name}")
            if not good:
                failures += 1
                print("      expected " + ("success" if ok else "failure") + f" with {expect!r}; exit {code}; tail:")
                print("      " + "\n      ".join(out.strip().splitlines()[-6:]))
            shutil.rmtree(work, ignore_errors=True)
        # The axiom audit on its own: bypass the scan and let Lean build a `sorry`.
        work = pathlib.Path(tmp) / "audit"
        shutil.copytree(base, work, symlinks=True)
        head = BASELINE.split("theorem upper_3 : A3Challenge.Upper_3 := by", 1)[0]
        apply(work, {"Solution/Baseline.lean":
                     head + "theorem upper_3 : A3Challenge.Upper_3 := by\n  sorry\n\nend Solution\n"})
        run(["python3", "-I", "scripts/answer.py"], work)
        run(["lake", "build", "--log-level=error", "Challenge", "Solution"], work)
        code, out = run(["lake", "env", "lean", "Check/Verify.lean"], work)
        good = code != 0 and "depends on the axiom sorryAx" in out
        print(f"{'ok  ' if good else 'FAIL'}  axiom audit catches `sorry` even if the scan is bypassed")
        if not good:
            failures += 1
            print("      " + "\n      ".join(out.strip().splitlines()[-6:]))
        # A modified dependency: a file planted inside the pinned upstream library.
        planted = ROOT / ".lake" / "packages" / "general_stoch_to_det" / "stoch_to_det" / "Planted.lean"
        work = pathlib.Path(tmp) / "dep"
        shutil.copytree(base, work, symlinks=True)
        try:
            planted.write_text("theorem planted : True := trivial\n", encoding="utf-8")
            code, out = run(["bash", "scripts/check.sh", "--quick"], work)
        finally:
            planted.unlink(missing_ok=True)
        good = code != 0 and "has local changes" in out
        print(f"{'ok  ' if good else 'FAIL'}  modified dependency")
        if not good:
            failures += 1
            print("      " + "\n      ".join(out.strip().splitlines()[-6:]))
        # The pull-request path guard, on a throwaway git history.
        work = pathlib.Path(tmp) / "paths"
        shutil.copytree(base, work, symlinks=True)
        shutil.rmtree(work / ".lake", ignore_errors=True)
        git = ["git", "-c", "user.name=selftest", "-c", "user.email=selftest@example.invalid",
               "-c", "commit.gpgsign=false"]
        run(git + ["init", "-q", "-b", "main"], work)
        run(git + ["add", "-A"], work)
        run(git + ["commit", "-q", "-m", "base"], work)
        path_cases = [
            ("path guard: a solution-only change passes", {"Solution/New.lean": "theorem t : True := trivial\n"}, "changed paths ok", True),
            ("path guard: edited checker", {"scripts/check.sh": "APPEND:\n# edit\n"}, "outside Solution.lean", False),
            ("path guard: edited workflow", {"ci/check.yml": "APPEND:\n# edit\n"}, "outside Solution.lean", False),
            ("path guard: replaced live workflow", {".github/workflows/check.yml": "on: push\n"}, "outside Solution.lean", False),
            ("path guard: new workflow", {".github/workflows/extra.yml": "on: push\n"}, "outside Solution.lean", False),
            ("path guard: edited hash list", {"TRUSTED.sha256": "APPEND:\n"}, "outside Solution.lean", False),
            ("path guard: Lean file under lab/", {"lab/x.lean": "theorem t : True := trivial\n"}, "not allowed under lab/", False),
            ("path guard: symbolic link in the solution", {"Solution/L.lean": "SYMLINK:../Check/Verify.lean"}, "Symbolic links", False),
        ]
        for name, files, expect, ok in path_cases:
            run(git + ["checkout", "-q", "-B", "pr", "main"], work)
            apply(work, files)
            run(git + ["add", "-A"], work)
            run(git + ["commit", "-q", "-m", "pr"], work)
            code, out = run(["bash", "scripts/changed_paths.sh", "main", "pr"], work)
            good = (code == 0) == ok and expect in out
            print(f"{'ok  ' if good else 'FAIL'}  {name}")
            if not good:
                failures += 1
                print("      " + "\n      ".join(out.strip().splitlines()[-6:]))
            run(git + ["checkout", "-q", "main"], work)
        # A submission with no common ancestor must not slip past the diff.
        run(git + ["checkout", "-q", "--orphan", "orphan"], work)
        run(git + ["commit", "-q", "-m", "unrelated history"], work)
        code, out = run(["bash", "scripts/changed_paths.sh", "main", "orphan"], work)
        good = code != 0 and "changed paths ok" not in out
        print(f"{'ok  ' if good else 'FAIL'}  path guard: unrelated history")
        if not good:
            failures += 1
            print("      " + "\n      ".join(out.strip().splitlines()[-6:]))
    total = len(CASES) + 3 + len(path_cases)
    print(f"\n{total - failures}/{total} guards hold")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
