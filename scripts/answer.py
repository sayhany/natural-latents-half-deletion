#!/usr/bin/env python3
"""TRUSTED. Validate answer.json, render Challenge/A3.lean, and report what is claimed.

The score deletes half of the variables (rounded down): budget m = floor(n / 2) for n variables.

answer.json, every key optional but at least one claim required:

  {"upper":        {"<n>": "<rational>", ...},   # T <= c * tau for every finite law on n variables
   "lower":        {"<n>": "<rational>", ...},   # some finite law on n variables has T > c * tau
   "growth":       {"coeff": "<rational>", "expo": "<rational>"},  # C(n) > coeff * n^expo, all n >= 2
   "upper_growth": {"coeff": "<rational>", "expo": "<rational>"},  # C(n) <= coeff * n^expo, all n >= 2
   "resolution":   "unbounded" | "dimension_free"}

<n> is the number of variables, 2 to 64. <rational> is exact and nonnegative: "12", "4.25", "17/4".
Exponents (growth.expo, upper_growth.expo) are at most 100 with a denominator of at most 100, so
that every consistency check below is exact. Coefficients of growth and upper_growth are positive.
Each claim needs a theorem of the matching name in Solution.lean or Solution/:

  upper n       ->  theorem Solution.upper_<n>     : A3Challenge.Upper_<n>
  lower n       ->  theorem Solution.lower_<n>     : A3Challenge.Lower_<n>
  growth        ->  theorem Solution.growth        : A3Challenge.Growth
  upper_growth  ->  theorem Solution.upper_growth  : A3Challenge.UpperGrowth
  resolution    ->  theorem Solution.resolution    : A3Challenge.Resolution

Claims that contradict each other are rejected. A lower bound L and an upper bound U at the same n
contradict each other exactly when L >= U (tau >= 0), so the checks are:
  lower[n] >= upper[n];  lower[n] >= upper_growth at n;  growth at n >= upper[n];
  growth at n >= upper_growth at n, for some n >= 2;  unbounded with upper_growth.expo = 0;
  dimension_free with growth.expo > 0.

Usage: answer.py [--report] [--claims-file PATH]
`--report --verified` is for scripts/check.sh alone, after every check has passed.
"""
import json, pathlib, re, sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
RAT = re.compile(r"^(\d{1,60})(?:\.(\d{1,60}))?(?:/(\d{1,60}))?$")
NVAR = re.compile(r"^[1-9]\d?$")
KEYS = {"upper", "lower", "growth", "upper_growth", "resolution"}
RESOLUTIONS = {"unbounded": "Unbounded", "dimension_free": "DimensionFree"}
# What was already proved when the challenge was frozen. Used only to report progress.
BASELINE_UPPER = {3: Fraction(40743), 4: Fraction(422538)}
NMIN, NMAX = 2, 64
EXPO_MAX, EXPO_DEN_MAX = 100, 100
BASELINE_LOWER = {}


def fail(msg):
    raise SystemExit(f"answer.json rejected: {msg}")


def rat(s, what):
    if not isinstance(s, str):
        fail(f"{what} must be a string holding an exact rational")
    m = RAT.match(s.strip())
    if not m:
        fail(f"{what} is not an exact nonnegative rational: {s!r}")
    whole, frac, den = m.groups()
    if frac and den:
        fail(f"{what}: use a decimal point or a fraction, not both")
    if den:
        if int(den) == 0:
            fail(f"{what}: zero denominator")
        return Fraction(int(whole), int(den))
    if frac:
        return Fraction(int(whole + frac), 10 ** len(frac))
    return Fraction(int(whole))


def lean(q):
    return f"(({q.numerator} : ℝ) / ({q.denominator} : ℝ))"


def table(obj, what):
    if not isinstance(obj, dict):
        fail(f"{what} must be an object mapping a number of variables to a rational")
    out = {}
    for k, v in obj.items():
        if not isinstance(k, str) or not NVAR.match(k) or not 2 <= int(k) <= 64:
            fail(f"{what}: {k!r} is not a number of variables between 2 and 64")
        out[int(k)] = rat(v, f"{what}[{k}]")
    return out


def power_claim(obj, what):
    if not isinstance(obj, dict) or set(obj) != {"coeff", "expo"}:
        fail(f'{what} must be {{"coeff": ..., "expo": ...}}')
    coeff, expo = rat(obj["coeff"], f"{what}.coeff"), rat(obj["expo"], f"{what}.expo")
    if coeff <= 0:
        fail(f"{what}.coeff must be positive")
    if expo > EXPO_MAX or expo.denominator > EXPO_DEN_MAX:
        fail(f"{what}.expo must be at most {EXPO_MAX} with a denominator of at most {EXPO_DEN_MAX}")
    return coeff, expo


def below(c1, e1, c2, e2, n):
    """Exactly decide c1 * n^e1 < c2 * n^e2 for rationals c1 >= 0, c2 > 0, e1, e2 and an integer
    n >= 2. With d = e2 - e1 = P/Q (Q > 0) the inequality is (c1/c2)^Q < n^P."""
    if c2 == 0:
        return False
    if c1 == 0:
        return True
    d = e2 - e1
    P, Q = d.numerator, d.denominator
    lhs = (c1 / c2) ** Q
    return lhs < n ** P if P >= 0 else lhs * n ** (-P) < 1


def growth_below_power(c1, e1, c2, e2):
    """c1 * n^e1 < c2 * n^e2 for every integer n >= 2 (n unbounded)."""
    if e1 > e2:
        return False
    if e1 == e2:
        return c1 < c2
    # e2 > e1: (c2/c1) n^(e2 - e1) increases with n, so n = 2 is the binding case.
    return below(c1, e1, c2, e2, 2)


def load():
    try:
        ans = json.loads((ROOT / "answer.json").read_text(encoding="utf-8"))
    except Exception as e:  # noqa: BLE001
        fail(f"not valid JSON ({e})")
    if not isinstance(ans, dict) or set(ans) - KEYS:
        fail(f"top level must be an object with keys among {sorted(KEYS)}")
    upper = table(ans.get("upper", {}), "upper")
    lower = table(ans.get("lower", {}), "lower")
    growth = ans.get("growth")
    if growth is not None:
        growth = power_claim(growth, "growth")
    ugrowth = ans.get("upper_growth")
    if ugrowth is not None:
        ugrowth = power_claim(ugrowth, "upper_growth")
    res = ans.get("resolution")
    if res is not None and res not in RESOLUTIONS:
        fail(f"resolution must be one of {sorted(RESOLUTIONS)} or absent")
    for n in sorted(set(upper) & set(lower)):
        if lower[n] >= upper[n]:
            fail(f"lower[{n}] >= upper[{n}]: the two claims contradict each other")
    if res == "dimension_free" and growth is not None and growth[1] > 0:
        fail("dimension_free contradicts a growth claim with positive exponent")
    if growth is not None:
        for n in sorted(upper):
            if not below(growth[0], growth[1], upper[n], Fraction(0), n):
                fail(f"growth at n = {n} is >= upper[{n}]: the two claims contradict each other")
    if ugrowth is not None:
        for n in sorted(lower):
            if not below(lower[n], Fraction(0), ugrowth[0], ugrowth[1], n):
                fail(f"lower[{n}] >= upper_growth at n = {n}: the two claims contradict each other")
        if growth is not None and not growth_below_power(growth[0], growth[1], ugrowth[0], ugrowth[1]):
            fail("growth >= upper_growth for some n >= 2: the two claims contradict each other")
        if res == "unbounded" and ugrowth[1] == 0:
            fail("unbounded contradicts upper_growth with exponent 0 (that is dimension_free)")
    if not (upper or lower or growth or ugrowth or res):
        fail("no claim at all")
    return upper, lower, growth, ugrowth, res


def render(upper, lower, growth, ugrowth, res):
    lines, claims = [], []
    for n in sorted(upper):
        lines += [f"/-- Claimed: `T ≤ c · τ` for every finite law on {n} variables. -/",
                  f"def Upper_{n} : Prop := UpperAt {n - 2} {lean(upper[n])}", ""]
        claims.append((f"upper_{n}", f"Upper_{n}"))
    for n in sorted(lower):
        lines += [f"/-- Claimed: some finite law on {n} variables has `T > c · τ`. -/",
                  f"def Lower_{n} : Prop := LowerAt {n - 2} {lean(lower[n])}", ""]
        claims.append((f"lower_{n}", f"Lower_{n}"))
    if growth is not None:
        lines += ["/-- Claimed: the constant for `n` variables exceeds `coeff · n ^ expo`, for every `n ≥ 2`. -/",
                  f"def Growth : Prop := GrowsAt {lean(growth[0])} {lean(growth[1])}", ""]
        claims.append(("growth", "Growth"))
    if ugrowth is not None:
        lines += ["/-- Claimed: the constant for `n` variables is at most `coeff · n ^ expo`, for every `n ≥ 2`. -/",
                  f"def UpperGrowth : Prop := UpperGrowsAt {lean(ugrowth[0])} {lean(ugrowth[1])}", ""]
        claims.append(("upper_growth", "UpperGrowth"))
    if res is not None:
        lines += ["/-- Claimed resolution of the headline question. -/",
                  f"def Resolution : Prop := {RESOLUTIONS[res]}", ""]
        claims.append(("resolution", "Resolution"))
    tmpl = (ROOT / "Challenge" / "A3.lean.in").read_text(encoding="utf-8")
    if tmpl.count("@CLAIMS@") != 1:
        raise SystemExit("Challenge/A3.lean.in must contain @CLAIMS@ exactly once")
    out = tmpl.replace("@CLAIMS@", "\n".join(lines).rstrip())
    target = ROOT / "Challenge" / "A3.lean"
    if not target.exists() or target.read_text(encoding="utf-8") != out:
        target.write_text(out, encoding="utf-8")  # untouched when unchanged, so Lake does not rebuild
    return claims


def fmt(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator} (≈{float(q):.6g})"


def report(upper, lower, growth, ugrowth, res, verified):
    if verified:
        print("proved (every line below was checked by the Lean kernel)")
    else:
        print("CLAIMED in answer.json, NOT VERIFIED. Only scripts/check.sh and the `check` workflow verify.")
    for n in sorted(set(upper) | set(lower)):
        lo = f"C({n}) > {fmt(lower[n])}" if n in lower else f"C({n}) > ?"
        hi = f"C({n}) ≤ {fmt(upper[n])}" if n in upper else f"C({n}) ≤ ?"
        notes = []
        if n in upper and (n not in BASELINE_UPPER or upper[n] < BASELINE_UPPER[n]):
            notes.append("upper is new")
        if n in lower and (n not in BASELINE_LOWER or lower[n] > BASELINE_LOWER[n]):
            notes.append("lower is new")
        print(f"  n = {n:<2}  {lo:<34} {hi:<34} {'  [' + ', '.join(notes) + ']' if notes else ''}")
    grows = [(a, b) for a in sorted(upper) for b in sorted(lower) if a < b and lower[b] >= upper[a]]
    for a, b in grows:
        print(f"  growth certified between sizes: C({b}) > C({a})")
    if growth is not None:
        print(f"  C(n) > {fmt(growth[0])} · n^{fmt(growth[1])} for every n ≥ 2")
    if ugrowth is not None:
        note = "  (exponent 0: this is DimensionFree; claim the resolution to close the question)" \
            if ugrowth[1] == 0 and res is None else ""
        print(f"  C(n) ≤ {fmt(ugrowth[0])} · n^{fmt(ugrowth[1])} for every n ≥ 2{note}")
    if not verified:
        print("status: UNVERIFIED")
    elif res is None:
        print("status: OPEN (neither `Unbounded` nor `DimensionFree` is proved)")
    else:
        print(f"status: RESOLVED ({res})")


def main():
    args = sys.argv[1:]
    upper, lower, growth, ugrowth, res = load()
    claims = render(upper, lower, growth, ugrowth, res)
    if "--claims-file" in args:
        pathlib.Path(args[args.index("--claims-file") + 1]).write_text(
            "".join(f"Solution.{t} A3Challenge.{s}\n" for t, s in claims), encoding="utf-8")
    if "--report" in args:
        report(upper, lower, growth, ugrowth, res, "--verified" in args)
    else:
        print(f"answer.json ok: {len(claims)} claim(s): " + ", ".join(s for _, s in claims))


if __name__ == "__main__":
    main()
