module

import all OrbitProof
import all OrbitProof.Algebra.Composite
import all OrbitProof.Algebra.Disjoint
import all OrbitProof.Algebra.Domain
import all OrbitProof.Algebra.Full
import all OrbitProof.Algebra.Localize
import all OrbitProof.Algebra.MatrixSpec
import all OrbitProof.Algebra.PlaneRank
import all OrbitProof.Algebra.Rows
import all OrbitProof.Algebra.Separation
import all OrbitProof.Algebra.Sharp
import all OrbitProof.Algebra.Specialize
import all OrbitProof.Algebra.Transfer
import all OrbitProof.Conjugation.Orbit
import all OrbitProof.Conjugation.Real
import all OrbitProof.Conjugation.Roots
import all OrbitProof.Corollaries
import all OrbitProof.Estimates.Arch
import all OrbitProof.Estimates.Block
import all OrbitProof.Estimates.Clear
import all OrbitProof.Estimates.Column
import all OrbitProof.Estimates.Cost
import all OrbitProof.Estimates.Escape
import all OrbitProof.Estimates.Expansion
import all OrbitProof.Estimates.Finite
import all OrbitProof.Estimates.FiniteRate
import all OrbitProof.Estimates.FixedFormula
import all OrbitProof.Estimates.Marked
import all OrbitProof.Estimates.OnPlane
import all OrbitProof.Estimates.Outside
import all OrbitProof.Estimates.PlaceVersion
import all OrbitProof.Estimates.Product
import all OrbitProof.Estimates.RankForm
import all OrbitProof.Estimates.RankLoss
import all OrbitProof.Estimates.RankTest
import all OrbitProof.Estimates.Rate
import all OrbitProof.Estimates.Residual
import all OrbitProof.Estimates.Rows
import all OrbitProof.Estimates.Scalar
import all OrbitProof.Estimates.ScalarArch
import all OrbitProof.Estimates.ScalarSpec
import all OrbitProof.Estimates.ScalarStage
import all OrbitProof.Estimates.Stage
import all OrbitProof.Estimates.TestRows
import all OrbitProof.Estimates.Threshold
import all OrbitProof.Estimates.Weight
import all OrbitProof.Estimates.WeightPlus
import all OrbitProof.Estimates.WeightSpec
import all OrbitProof.Estimates.WeightStage
import all OrbitProof.Estimates.Witness
import all OrbitProof.Examples.Applications
import all OrbitProof.Examples.Argument
import all OrbitProof.Examples.Auxiliary
import all OrbitProof.Examples.AuxiliarySequence
import all OrbitProof.Examples.BadShift
import all OrbitProof.Examples.BoxSequence
import all OrbitProof.Examples.Columns
import all OrbitProof.Examples.Dirichlet
import all OrbitProof.Examples.Explicit
import all OrbitProof.Examples.Factors
import all OrbitProof.Examples.Height
import all OrbitProof.Examples.Numerical
import all OrbitProof.Examples.Optimal
import all OrbitProof.Examples.OptimalSequence
import all OrbitProof.Examples.Pair
import all OrbitProof.Examples.Pigeonhole
import all OrbitProof.Examples.Power
import all OrbitProof.Examples.PowerData
import all OrbitProof.Examples.Projection
import all OrbitProof.Examples.RationalFamily
import all OrbitProof.Examples.Rectangle
import all OrbitProof.Examples.Remainder
import all OrbitProof.Examples.RemainderR0
import all OrbitProof.Examples.ShiftLimit
import all OrbitProof.Examples.ShiftSequence
import all OrbitProof.Examples.Simultaneous
import all OrbitProof.Examples.Wronskian
import all OrbitProof.Filtration.Bidegree
import all OrbitProof.Filtration.Blocks
import all OrbitProof.Filtration.Chart
import all OrbitProof.Filtration.ColumnBasis
import all OrbitProof.Filtration.Conjugate
import all OrbitProof.Filtration.Evaluation
import all OrbitProof.Filtration.Greedy
import all OrbitProof.Filtration.Growth
import all OrbitProof.Filtration.Lift
import all OrbitProof.Filtration.Limit
import all OrbitProof.Filtration.Minor
import all OrbitProof.Filtration.Plane
import all OrbitProof.Filtration.Plateau
import all OrbitProof.Filtration.Result
import all OrbitProof.Filtration.Stabilize
import all OrbitProof.Input.Height
import all OrbitProof.Input.Periods
import all OrbitProof.Input.Subspace
import all OrbitProof.Library
import all OrbitProof.Matrix.Addition
import all OrbitProof.Matrix.Application
import all OrbitProof.Matrix.Bases
import all OrbitProof.Matrix.Encode
import all OrbitProof.Matrix.Exponents
import all OrbitProof.Matrix.Extract
import all OrbitProof.Matrix.Height
import all OrbitProof.Matrix.Joint
import all OrbitProof.Matrix.Mixed
import all OrbitProof.Matrix.Pack
import all OrbitProof.Matrix.Parameters
import all OrbitProof.Matrix.Positive
import all OrbitProof.Matrix.ProductSpec
import all OrbitProof.Matrix.Rank
import all OrbitProof.Matrix.Restricted
import all OrbitProof.Matrix.Retained
import all OrbitProof.Matrix.Transfer
import all OrbitProof.Matrix.Truncate
import all OrbitProof.Matrix.Weak
import all OrbitProof.Nearest.Bound
import all OrbitProof.Nearest.Budget
import all OrbitProof.Nearest.Restriction
import all OrbitProof.Nearest.Scale
import all OrbitProof.Nearest.Shift
import all OrbitProof.OptimalFamily.Columns
import all OrbitProof.OptimalFamily.Final
import all OrbitProof.OptimalFamily.Remainder
import all OrbitProof.OptimalFamily.Sharp
import all OrbitProof.Orbit.Basic
import all OrbitProof.Orbit.Conjugates
import all OrbitProof.Orbit.Factorial
import all OrbitProof.Orbit.Factorial.Cut
import all OrbitProof.Orbit.Factorial.Examples
import all OrbitProof.Orbit.Factorial.Lines
import all OrbitProof.Orbit.Factorial.Series
import all OrbitProof.Orbit.Families
import all OrbitProof.Orbit.Field
import all OrbitProof.Orbit.Joint
import all OrbitProof.Orbit.Places
import all OrbitProof.Orbit.Polynomial
import all OrbitProof.Orbit.Subsequence
import all OrbitProof.Pivot.ArchAt
import all OrbitProof.Pivot.AtPlace
import all OrbitProof.Pivot.BlockDet
import all OrbitProof.Pivot.BlockExpansion
import all OrbitProof.Pivot.Cofactor
import all OrbitProof.Pivot.Comparison
import all OrbitProof.Pivot.Coordinates
import all OrbitProof.Pivot.DetEstimate
import all OrbitProof.Pivot.DetPolynomial
import all OrbitProof.Pivot.Limit
import all OrbitProof.Pivot.Moving
import all OrbitProof.Pivot.MovingRate
import all OrbitProof.Pivot.Pivot
import all OrbitProof.Pivot.Rank
import all OrbitProof.Pivot.Represent
import all OrbitProof.Pivot.Scale
import all OrbitProof.Pivot.Selection
import all OrbitProof.Pivot.Tensor
import all OrbitProof.Pivot.ValueKernel
import all OrbitProof.RealExample.Complex
import all OrbitProof.RealExample.Final
import all OrbitProof.RealExample.Minors
import all OrbitProof.RealExample.Power
import all OrbitProof.RealExample.Real
import all OrbitProof.RealPlanes.Adjoin
import all OrbitProof.RealPlanes.Closure
import all OrbitProof.RealPlanes.Complex
import all OrbitProof.RealPlanes.Descent
import all OrbitProof.RealPlanes.Final
import all OrbitProof.RealPlanes.Formal
import all OrbitProof.RealPlanes.Germ
import all OrbitProof.RealPlanes.Matrix
import all OrbitProof.RealPlanes.Polynomial
import all OrbitProof.RealPlanes.Tensor
import all OrbitProof.Simultaneous.Bounds
import all OrbitProof.Simultaneous.Box
import all OrbitProof.Simultaneous.Diagonal
import all OrbitProof.Simultaneous.Final
import all OrbitProof.Simultaneous.Limits
import all OrbitProof.Simultaneous.Lower
import all OrbitProof.Simultaneous.Spec
import all OrbitProof.Weights
import all OrbitReview.Solution

/-!
Run from the package root. The independent reference is never imported here.
A module is audited by its defining name, irrespective of the namespaces of
the declarations inside it. The separate VerifyExternal entry point covers
the entire union of the period and logarithm libraries.
-/

open Lean OrbitProof OAI.NumberTheory.Transcendence

example : Curves.periodField.LinearDisjoint orbitField := periodSeparation

section
variable {Ω : IntermediateField k ℂ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  (hΩ : ST Ω) (X : Matrix I J (composite Ω)) (hX : R0 X)
  (hreal : ∀ i j, (X i j : ℂ).im = 0)

example (hΩ : ST Ω) : ScalarBound Ω := scalarEstimate hΩ

example (hΩ : ST Ω) : Ω.LinearDisjoint orbitField ∧
    (composite Ω).LinearDisjoint orbitClosure ∧ composite Ω ⊓ orbitClosure = ⊥ :=
  separationFull hΩ

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
example : WeakWeightBound (composite Ω).val.toRingHom (sharp (separation hΩ))
    (rightScalar Ω) := weight hΩ

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
example : WeightBound (composite Ω).val.toRingHom (sharp (separation hΩ))
    (rightScalar Ω) := weightAndRank hΩ

include hΩ hX hreal in
example : ParameterBound (composite Ω).val.toRingHom X := R0.parameters hΩ hX hreal

include hΩ hX hreal in
example : ShiftBound (composite Ω).val.toRingHom X := R0.shift hΩ hX hreal

include hΩ hX hreal in
example : NearestBound (composite Ω).val.toRingHom X := R0.nearest hΩ hX hreal

include hΩ hX hreal in
example : NearestShiftBound (composite Ω).val.toRingHom X := R0.nearestShift hΩ hX hreal

example (hΩ : ST Ω) {x : ℝ} (hx : (x : ℂ) ∈ composite Ω)
    (ht : (x : ℂ) ∉ orbitField) {d : ℕ} (hd : 0 < d) : Approx.powerExponent x d = d :=
  power_approximation hΩ hx ht hd

example (hΩ : ST Ω) {x : ℝ} (hx : (x : ℂ) ∈ composite Ω)
    (ht : (x : ℂ) ∉ orbitField) : ∃ b : ℝ, (b : ℂ) ∉ composite Ω ∧ Approx.BadShift x b :=
  shift_counterexample hΩ hx ht

example (hΩ : ST Ω) (X : Matrix I J (composite Ω)) :
    FR (separation hΩ) X ↔
      ∀ C : Matrix (J ⊕ I) I orbitClosure, (∀ i j, (C i j : ℂ).im = 0) →
        LinearIndependent orbitClosure C.col →
          ((errorMatrix X).map (fun x => (x : ℂ)) * C.map (fun x => (x : ℂ))).det ≠ 0 :=
  realTests_iff (separation hΩ)

include hΩ hreal in
example (hr : R0Real X) : ParameterBound (composite Ω).val.toRingHom X ∧
    ShiftBound (composite Ω).val.toRingHom X ∧
    NearestShiftBound (composite Ω).val.toRingHom X ∧
    NearestBound (composite Ω).val.toRingHom X :=
  ⟨hr.parameters hΩ hreal, hr.shift hΩ hreal, hr.nearestShift hΩ hreal, hr.nearest hΩ hreal⟩

example :
    let z := Real.pi + ∑' j : ℕ, ((10 : ℝ) ^ (Nat.factorial (j + 1)))⁻¹
    let x := (⟨(z : ℂ), explicit_mem⟩ : composite Curves.periodField)
    let A : Matrix (Fin 2) (Fin 2) (composite Curves.periodField) := !![x, -(x ^ 2); x ^ 2, x]
    FR periodSeparation A ∧ R0Real A ∧ ¬ R0 A ∧
      ParameterBound (composite Curves.periodField).val.toRingHom A :=
  RealExample.explicit_twist

example {d : ℕ} (hd : 0 < d) : Approx.powerExponent explicitArgument d = d :=
  explicit_power hd

example {n m k₀ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (h : Simultaneous.Lower A)
    (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    ∃ q h p, Simultaneous.Witness A α v q h p :=
  Simultaneous.optimal h hm hn α v hα hv hs

end

private def required : List (String × Name) :=
  [("CP", `OrbitProof.curvePeriodProjective),
   ("PI", `OrbitProof.piBridge),
   ("ST", `OrbitProof.periodST),
   ("E", `OrbitProof.joint_approximation),
   ("DOM", `OrbitProof.tensorDomain),
   ("STAB", `OrbitProof.stabilize),
   ("GROW", `OrbitProof.growth),
   ("COST", `OrbitProof.columnCostAtPlaces),
   ("PLANE", `OrbitProof.filtered_plane),
   ("BLOCK", `OrbitProof.extend_blocks),
   ("LIFT", `OrbitProof.lift),
   ("SCALE", `OrbitProof.scales),
   ("PIVOT", `OrbitProof.pivot),
   ("TENSOR", `OrbitProof.tensorRows),
   ("SCALAR", `OrbitProof.scalarEstimateAtPlaces),
   ("SEP", `OrbitProof.periodSeparationFull),
   ("SHARP", `OrbitProof.sharp),
   ("W", `OrbitProof.weight),
   ("DET", `OrbitProof.ScalarBound.exclude_moving),
   ("WPLUS", `OrbitProof.weightAndRank),
   ("R0", `OrbitProof.R0.transfer),
   ("ADD", `OrbitProof.addWeights),
   ("R", `OrbitProof.R0.nearest),
   ("RPP", `OrbitProof.R0.parameters),
   ("RP", `OrbitProof.R0.shift),
   ("WR", `OrbitProof.shifted_remainders),
   ("LAMBDA", `OrbitProof.factorialOrbit),
   ("EXPLICIT", `OrbitReview.wronskian_perturbed),
   ("POWER", `OrbitProof.power_approximation),
   ("OPT", `OrbitProof.optimal_powers),
   ("REAL", `OrbitProof.R0Real.parameters),
   ("REALEX", `OrbitProof.RealExample.explicit_twist),
   ("SIMOPT", `OrbitProof.Simultaneous.optimal)]

private def localModule (m : Name) : Bool :=
  (`OrbitProof).isPrefixOf m || m == `OrbitReview.Solution

private def audited (m : Name) : Bool :=
  localModule m || (`OAI).isPrefixOf m

private def proofDependencies (env : Environment) (decls : NameSet) (root : Name) :
    CoreM NameSet := do
  let mut stack := #[root]
  let mut seen : NameSet := {}
  repeat
    let some n := stack.back? | break
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      if decls.contains dep then stack := stack.push dep
  return seen

private def requirePath (env : Environment) (decls : NameSet) (root : Name)
    (must : List Name) (forbidden : List Name := []) : CoreM Unit := do
  let seen ← proofDependencies env decls root
  for dep in must do
    unless seen.contains dep do throwError "Missing proof dependency from {root} to {dep}"
  for dep in forbidden do
    if seen.contains dep then throwError "Unexpected proof dependency from {root} to {dep}"
  logInfo m!"Checked proof dependencies of {root}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut errors : Array String := #[]
  let mut localDecls : NameSet := {}
  let mut imported : NameSet := {}
  -- Traverse the main proof root independently of the solution imports.
  let mut work := #[`OrbitProof]
  repeat
    let some m := work.back? | break
    work := work.pop
    if imported.contains m then continue
    imported := imported.insert m
    let some i := mods.idxOf? m | throwError "Missing module {m}"
    for imp in env.header.moduleData[i]!.imports do
      if localModule imp.module then work := work.push imp.module
  let table ← IO.FS.readFile "checks/modules.tsv"
  let mut indexed : NameSet := {}
  let mut represented : Array String := #[]
  let mut moduleClaims : NameMap (List String) := {}
  for line in (table.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [modName, ids] := line.splitOn "\t" | throwError "Malformed module row {line}"
    let m := modName.toName
    if indexed.contains m || !localModule m || !mods.contains m then
      throwError "Unexpected indexed module {m}"
    indexed := indexed.insert m
    moduleClaims := moduleClaims.insert m (ids.splitOn " ")
    for id in ids.splitOn " " do
      unless (required.map Prod.fst).contains id do throwError "Invalid module claim {m} / {id}"
      represented := represented.push id
  for i in [:mods.size] do
    let m := mods[i]!
    if (`OrbitReview).isPrefixOf m && m != `OrbitReview.Solution then
      throwError "Unexpected review module {m}"
    if !localModule m then continue
    let data := env.header.moduleData[i]!
    if m != `OrbitProof && !indexed.contains m then
      errors := errors.push s!"Unmapped module {m}"
    if m != `OrbitReview.Solution && !imported.contains m then
      errors := errors.push s!"Outside the main proof root {m}"
    let path : System.FilePath := (m.toString.replace "." "/") ++ ".lean"
    unless ← path.pathExists do errors := errors.push s!"Missing source {path}"
    for c in data.constants do
      unless (env.find? c.name).isSome do throwError "Missing declaration {c.name}"
      let axs ← collectAxioms c.name
      unless axs.all allowed.contains do
        errors := errors.push s!"{m} / {c.name} depends on {axs}"
      count := count + 1
      if c.isTheorem then thms := thms + 1
      localDecls := localDecls.insert c.name
    logInfo m!"{m} checked {data.constants.size} declarations"
  logInfo m!"Axiom audit checked {count} local declarations ({thms} theorems)"
  for path in ← System.FilePath.walkDir "OrbitProof" do
    if path.extension != some "lean" then continue
    let m := ((path.withExtension "").toString.replace "/" ".").toName
    unless imported.contains m do errors := errors.push s!"Missing module {m}"
  for path in ← System.FilePath.walkDir "OrbitReview" do
    if path.extension != some "lean" then continue
    unless ["OrbitReview/Solution.lean", "OrbitReview/Challenge.lean"].contains path.toString do
      throwError "Unexpected comparison file {path}"
  let tex ← IO.FS.readFile "paper/main.tex"
  let labels := ((tex.splitOn "\\label{").drop 1).map fun x => (x.splitOn "}").head!
  unless labels.eraseDups.length == labels.length do throwError "Duplicate TeX label"
  let claims ← IO.FS.readFile "checks/claims.tsv"
  let mut used := #[]
  let mut ids := #[]
  let mut pending := #[]
  let mut mapped : NameSet := {}
  for line in (claims.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let [id, status, positions, names] := line.splitOn "\t" | throwError "Malformed row {line}"
    if !(required.map Prod.fst).contains id || ids.contains id then throwError "Unexpected claim {id}"
    ids := ids.push id
    for pos in positions.splitOn " " do
      unless labels.contains pos do errors := errors.push s!"Unknown TeX label {pos}"
      used := used.push pos
    if status == "pending" then pending := pending.push id
    else if status != "linked" || names == "-" then throwError "Invalid claim status {id}"
    if names == "-" then continue
    let some goal := required.lookup id | throwError "Unexpected claim {id}"
    unless (names.splitOn " ").contains goal.toString do
      errors := errors.push s!"Missing conclusion {goal} for {id}"
    let mut hasTheorem := false
    for decl in names.splitOn " " do
      let n := decl.toName
      let some idx := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
      let some ci := env.find? n | throwError "Inaccessible declaration {n}"
      unless audited mods[idx.toNat]! do throwError "Unexamined module for {n}"
      if ci.isTheorem then hasTheorem := true
      mapped := mapped.insert n
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Unexpected axioms for {n} / {axs}"
      let m := mods[idx.toNat]!
      if localModule m && !((moduleClaims.find? m).getD []).contains id then
        errors := errors.push s!"Missing module link {id} / {m}"
      logInfo m!"{id} / {m} / {n} / {axs}"
    unless hasTheorem do errors := errors.push s!"No theorem listed for {id}"
  for (id, _) in required do
    unless ids.contains id do errors := errors.push s!"Missing claim {id}"
    unless represented.contains id do errors := errors.push s!"Missing module for {id}"
  for pos in labels do
    unless used.contains pos do errors := errors.push s!"Unmapped label {pos}"
  for n in [`OrbitReview.wronskian_perturbed, `OrbitProof.periodSeparationFull,
      `OrbitProof.weight, `OrbitProof.weightAndRank, `OrbitProof.R0.parameters,
      `OrbitProof.R0.nearest, `OrbitProof.R0.shift, `OrbitProof.R0.nearestShift,
      `OrbitProof.explicit_pair, `OrbitProof.shifted_remainders, `OrbitProof.power_approximation,
      `OrbitProof.optimal_powers, `OrbitProof.auxiliary_exponent, `OrbitProof.shift_counterexample,
      `OrbitProof.optimal_sequence, `OrbitProof.auxiliary_sequence,
      `OrbitProof.shift_counterexample_sequence,
      `OrbitProof.R0Real.fr, `OrbitProof.FR.r0Real, `OrbitProof.realTests_iff,
      `OrbitProof.FR.parameters, `OrbitProof.R0Real.parameters, `OrbitProof.R0Real.nearest,
      `OrbitProof.R0Real.shift, `OrbitProof.R0Real.nearestShift, `OrbitProof.explicit_power,
      `OrbitProof.RealExample.strict_parameters, `OrbitProof.RealExample.explicit_twist,
      `OrbitProof.R0Real.simultaneous, `OrbitProof.Simultaneous.optimal,
      `OrbitProof.Simultaneous.Optimal.sharp, `OrbitProof.explicitFamily_optimal,
      `OrbitProof.explicitFamily_uniform] do
    unless mapped.contains n do errors := errors.push s!"Unmapped conclusion {n}"
  logInfo m!"Mapped {ids.size} claims and {labels.length} TeX labels"
  logInfo m!"Unfinished claims ({pending.size}) {pending}"
  if !errors.isEmpty then throwError "{String.intercalate "\n" errors.toList}"
  for n in [`OAI.NumberTheory.Transcendence.CurvePeriods.curve_period_subspace_theorem,
      `OAI.NumberTheory.Transcendence.Curves.pi_mem_periodField,
      `OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled] do
    unless mapped.contains n do throwError "Missing external input {n}"
    localDecls := localDecls.insert n
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.periodSeparationFull
    [`OrbitProof.periodST, `OrbitProof.scalarEstimate, `OrbitProof.separation, `OrbitProof.tensorDomain,
     `OAI.NumberTheory.Transcendence.CurvePeriods.curve_period_subspace_theorem]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.R0.nearest
    [`OrbitProof.weight, `OrbitProof.nearest, `OrbitProof.R0.transfer]
    [`OrbitProof.weightAndRank, `OrbitProof.WeightBound, `OrbitProof.ParameterBound, `OrbitProof.ShiftBound]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.R0.parameters
    [`OrbitProof.weightAndRank, `OrbitProof.addWeights, `OrbitProof.R0.transfer,
     `OrbitProof.R0.rows, `OrbitProof.ScalarBound.exclude_moving]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitReview.wronskian_perturbed
    [`OrbitProof.periodST, `OrbitProof.piBridge, `OrbitProof.factorialOrbit,
     `OrbitProof.R0.parameters, `OrbitProof.Wr.jets_det_ne_zero,
     `OAI.NumberTheory.Transcendence.Curves.pi_mem_periodField,
     `OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled,
     `OAI.NumberTheory.Transcendence.CurvePeriods.curve_period_subspace_theorem]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.optimal_sequence
    [`OrbitProof.Approx.optimal_along, `OrbitProof.Approx.optimal_threshold,
     `OrbitProof.Approx.box_limit, `OrbitProof.Approx.factor_lower, `OrbitProof.Approx.rest_bound,
     `OrbitProof.R0.shift]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.auxiliary_sequence
    [`OrbitProof.Approx.auxiliary_along, `OrbitProof.Approx.skew_threshold, `OrbitProof.remainders,
     `OrbitProof.Approx.box_limit, `OrbitProof.Approx.auxiliary_differences]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.shift_counterexample_sequence
    [`OrbitProof.Approx.increments, `OrbitProof.Approx.limit_of_steps,
     `OrbitProof.Approx.shifted_product_tail, `OrbitProof.remainders]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.R0Real.parameters
    [`OrbitProof.FR.parameters, `OrbitProof.FR.rows, `OrbitProof.FR.rank, `OrbitProof.addWeights,
     `OrbitProof.weightAndRank, `OrbitProof.R0Real.fr, `OrbitProof.RealDescent.tensor_specialize,
     `OrbitProof.RealDescent.finite_extension, `OrbitProof.simpleRootLimit, `OrbitProof.Admissible.conj]
    [`OrbitProof.R0.parameters, `OrbitProof.R0.transfer]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.R0Real.nearest
    [`OrbitProof.R0Real.parameters, `OrbitProof.R0Real.nearestShift, `OrbitProof.R0Real.shift]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.realTests_iff
    [`OrbitProof.FR.r0Real, `OrbitProof.R0Real.fr, `OrbitProof.RealDescent.eventually_minor,
     `OrbitProof.RealDescent.eventually_product, `OrbitProof.composite_disjoint]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.RealExample.explicit_twist
    [`OrbitProof.RealExample.strict_parameters, `OrbitProof.RealExample.real_obstruction,
     `OrbitProof.RealExample.complex_failure, `OrbitProof.RealExample.sharp_transcendental,
     `OrbitProof.FR.parameters, `OrbitProof.explicit_outside, `OrbitProof.periodST]
    [`OrbitProof.R0.parameters, `OrbitProof.R0Real.fr]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.explicit_power
    [`OrbitProof.power_approximation, `OrbitProof.explicit_outside, `OrbitProof.piBridge,
     `OrbitProof.factorialOrbit, `OrbitProof.periodST]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.Simultaneous.optimal
    [`OrbitProof.Simultaneous.diagonal, `OrbitProof.Simultaneous.weighted_box,
     `OrbitProof.Simultaneous.uniform, `OrbitProof.Simultaneous.lower_all,
     `OrbitProof.Simultaneous.height_control, `OrbitProof.Simultaneous.factor_limits]
    [`OrbitProof.weightAndRank, `OrbitProof.R0.parameters]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.R0Real.simultaneous
    [`OrbitProof.FR.columns, `OrbitProof.R0Real.parameters, `OrbitProof.FR.simultaneousOptimal,
     `OrbitProof.Simultaneous.optimal]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.Simultaneous.Optimal.sharp
    [`OrbitProof.Simultaneous.Witness.product_limit, `OrbitProof.Simultaneous.Witness.changed_limit,
     `OrbitProof.Simultaneous.Witness.exponent_failure, `OrbitProof.Simultaneous.Witness.factor_failure]
  Elab.Command.liftCoreM <| requirePath env localDecls `OrbitProof.explicitFamily_uniform
    [`OrbitProof.explicitFamily_optimal, `OrbitProof.familyRemainder_optimal,
     `OrbitProof.R0.columns, `OrbitProof.FR.columns, `OrbitProof.Simultaneous.optimal,
     `OrbitProof.wronskian_R0, `OrbitProof.explicit_outside, `OrbitProof.periodST]
  if !pending.isEmpty then throwError "Unfinished claims ({pending.size}) {pending}"
