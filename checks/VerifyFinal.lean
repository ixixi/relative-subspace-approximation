module

import all OrbitReview.Solution

set_option pp.all true in
#check OrbitReview.wronskian_perturbed
#print OrbitReview.wronskian_perturbed
#print axioms OrbitReview.wronskian_perturbed

/-! The comparison target and solution share the complete statement.
The independent target is never imported into this environment. -/

open Lean

run_cmd do
  let challenge ← IO.FS.readFile "OrbitReview/Challenge.lean"
  let solution ← IO.FS.readFile "OrbitReview/Solution.lean"
  let marker := "theorem wronskian_perturbed :"
  let [_, reference] := challenge.splitOn marker | throwError "Unexpected reference"
  let [_, proof] := solution.splitOn marker | throwError "Unexpected solution"
  let [statement, _] := reference.splitOn " := by\n" | throwError "Malformed reference"
  unless proof.startsWith (statement ++ " :=\n") do
    throwError "The statements of the solution and reference differ"
  let env ← getEnv
  if env.header.moduleNames.contains `OrbitReview.Challenge then
    throwError "Reference is in the solution imports"
  let n := `OrbitReview.wronskian_perturbed
  let some idx := env.getModuleIdxFor? n | throwError "Missing solution"
  unless env.header.moduleNames[idx.toNat]! == `OrbitReview.Solution do
    throwError "Unexpected solution module"
  let axs ← collectAxioms n
  unless axs.all #[`propext, `Classical.choice, `Quot.sound].contains do
    throwError "Unexpected axioms {axs}"
  logInfo "The statement is textually identical to the independent reference."
