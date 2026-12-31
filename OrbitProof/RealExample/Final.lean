module

public import OrbitProof.RealExample.Complex
public import OrbitProof.RealExample.Real
public import OrbitProof.RealPlanes.Closure
public import OrbitProof.Examples.Argument

/-! A strict enlargement of the family covered by the determinant test. -/

public section

namespace OrbitProof.RealExample

open OAI.NumberTheory.Transcendence

variable {Ω : IntermediateField k ℂ}

theorem twist_real {x : ℝ} (hx : (x : ℂ) ∈ composite Ω) :
    ∀ i j, (twist (F := composite Ω) (⟨x, hx⟩ : composite Ω) i j : ℂ).im = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twist, sq]

/-- The weaker test gives the full parameter bound although the complex
test fails for this same matrix. -/
theorem strict_parameters (hΩ : ST Ω) {x : ℝ} (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) :
    let X := twist (⟨x, hx⟩ : composite Ω)
    FR (separation hΩ) X ∧ R0Real X ∧ ¬ R0 X ∧ ParameterBound (composite Ω).val.toRingHom X := by
  have hr := real_test (separation hΩ) (x := ⟨x, hx⟩) hx'
  exact ⟨hr, hr.r0Real, complex_failure _, hr.parameters hΩ (twist_real hx)⟩

/-- Specialize to pi plus the decimal factorial series. -/
theorem explicit_twist :
    let X := twist (⟨explicitArgument, explicit_mem⟩ : composite Curves.periodField)
    FR periodSeparation X ∧ R0Real X ∧ ¬ R0 X ∧
      ParameterBound (composite Curves.periodField).val.toRingHom X :=
  strict_parameters periodST explicit_mem explicit_outside

end OrbitProof.RealExample
