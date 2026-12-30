import OrbitProof.Library
import OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace
import OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods

/-!
Run from the package root after building the two upstream entry points
and OrbitProof.Library. We use the import in ordinary mode so that private
declarations are also available. Membership in the audit is determined
by the defining module, including declarations in other namespaces.
-/

open Lean OrbitProof OAI.NumberTheory.Transcendence

example : ST Curves.periodField := periodST

example : Curves.periodField.LinearDisjoint orbitField := periodSeparation

example : Curves.periodField.LinearDisjoint orbitField ∧
    (composite Curves.periodField).LinearDisjoint orbitClosure ∧
    composite Curves.periodField ⊓ orbitClosure = ⊥ :=
  periodSeparationFull

example : (Real.pi : ℂ) ∈ Curves.periodField ∧ Transcendental ℚ Real.pi := piBridge

#check CurvePeriods.curve_period_subspace_theorem
#check Curves.pi_mem_periodField
#check Curves.log_mem_periodField
#check CurvePeriods.Approx.PiTranscendental.assembled
#check MixedTate.algebraicIndependent_logarithms
#print axioms CurvePeriods.curve_period_subspace_theorem
#print axioms Curves.pi_mem_periodField
#print axioms Curves.log_mem_periodField
#print axioms CurvePeriods.Approx.PiTranscendental.assembled
#print axioms MixedTate.algebraicIndependent_logarithms
#print axioms OrbitProof.periodST
#print axioms OrbitProof.periodSeparation
#print axioms OrbitProof.periodSeparationFull

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut libMods : Nat := 0
  let mut libCount : Nat := 0
  let mut libThms : Nat := 0
  let mut extMods : Nat := 0
  let mut extCount : Nat := 0
  let mut extThms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`OrbitReview).isPrefixOf m then
      throwError "Unexpected dependency in the library {m}"
    if !((`OAI).isPrefixOf m || (`OrbitProof).isPrefixOf m) then continue
    let rel := (m.toString.replace "." "/") ++ ".lean"
    let source : System.FilePath :=
      if (`OAI).isPrefixOf m then "vendor/oai/" ++ rel else rel
    unless ← source.pathExists do throwError "Missing source {source}"
    let mut nt : Nat := 0
    for c in data.constants do
      unless (env.find? c.name).isSome do throwError "Missing declaration {c.name}"
      let axs ← collectAxioms c.name
      unless axs.all allowed.contains do
        throwError "Unexpected axiom set in {m} / {c.name} / {axs}"
      if c.isTheorem then nt := nt + 1
    if (`OAI).isPrefixOf m then
      extMods := extMods + 1
      extCount := extCount + data.constants.size
      extThms := extThms + nt
    else
      libMods := libMods + 1
      libCount := libCount + data.constants.size
      libThms := libThms + nt
    logInfo m!"{m} checked {data.constants.size} declarations including {nt} theorems"
  for path in ← System.FilePath.walkDir "vendor/oai/OAI" do
    if path.extension != some "lean" then continue
    let rel := (path.withExtension "").toString.dropPrefix "vendor/oai/"
    let m := (rel.toString.replace "/" ".").toName
    unless env.header.moduleNames.contains m do throwError "Unexamined upstream module {m}"
  logInfo m!"Library {libMods} modules, {libCount} declarations, {libThms} theorems"
  logInfo m!"External {extMods} modules, {extCount} declarations, {extThms} theorems"
  unless libMods = 43 ∧ extMods = 1169 do throwError "Unexpected import closure"
