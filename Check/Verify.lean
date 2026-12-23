/-
TRUSTED verifier. Never edited by a solver.

For every claim that `scripts/answer.py` rendered into `Challenge/A3.lean`, it checks inside Lean:

1. a constant of the matching name exists in a `Solution` module and is a theorem
   (not a `def`, `opaque`, `axiom` or instance);
2. its type is *syntactically* the claim constant `A3Challenge.<Claim>`. That constant was
   elaborated in `Challenge/A3.lean`, a module that never imports the solution, so no notation,
   instance or option of the solver can change what the statement means;
3. the claim constant really lives in module `Challenge.A3`;
4. the theorem depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`
   (this also catches `sorry`, `native_decide` and any added axiom).

The proof term itself was checked by Lean's kernel when `Solution` was built, and
`scripts/check.sh` replays the whole environment in a fresh kernel afterwards.
-/
import Challenge.A3
import Solution

open Lean Elab Command

namespace CheckA3

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def moduleOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def checkTarget (thm stmt : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? thm
    | throwError "CHECK FAIL: missing theorem {thm}"
  match ci with
  | .thmInfo _ => pure ()
  | _ => throwError "CHECK FAIL: {thm} must be declared with `theorem`"
  unless ci.levelParams.isEmpty do
    throwError "CHECK FAIL: {thm} must not be universe polymorphic"
  unless ci.type == mkConst stmt do
    throwError "CHECK FAIL: the type of {thm} is not exactly {stmt}"
  unless moduleOf env stmt == some `Challenge.A3 do
    throwError "CHECK FAIL: {stmt} does not come from Challenge.A3"
  match moduleOf env thm with
  | some m =>
    unless m == `Solution || (`Solution).isPrefixOf m do
      throwError "CHECK FAIL: {thm} is declared in {m}, not in a Solution module"
  | none => throwError "CHECK FAIL: {thm} is not imported from a Solution module"
  let axs ← liftCoreM <| collectAxioms thm
  for a in axs do
    unless allowedAxioms.contains a do
      throwError "CHECK FAIL: {thm} depends on the axiom {a}"
  logInfo m!"CHECK PASS: {thm} proves {stmt}"

/-- Every claim name `scripts/answer.py` can render, with the theorem that must prove it. -/
def claimNames : List (String × String) :=
  (List.range 63).foldr
    (fun i acc =>
      (s!"upper_{i + 2}", s!"Upper_{i + 2}") :: (s!"lower_{i + 2}", s!"Lower_{i + 2}") :: acc)
    [("growth", "Growth"), ("upper_growth", "UpperGrowth"), ("resolution", "Resolution")]

elab "#verify_submission" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  for (t, s) in claimNames do
    let stmt := Name.mkStr `A3Challenge s
    if env.contains stmt then
      checkTarget (Name.mkStr `Solution t) stmt
      count := count + 1
  logInfo m!"CHECK DONE: {count} claim(s) verified"

end CheckA3

#verify_submission
