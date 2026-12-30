module

public import OrbitProof.Library
public import OrbitProof.Orbit.Factorial

/-! The real argument in the explicit family. -/

@[expose] public noncomputable section

namespace OrbitProof

open OAI.NumberTheory.Transcendence

def explicitArgument : ℝ := Real.pi + factorialSeries

theorem pi_outside : (Real.pi : ℂ) ∉ orbitField := by
  intro h
  have hi : (Real.pi : ℂ) ∈ Curves.periodField ⊓ orbitField := ⟨piBridge.1,h⟩
  rw [periodSeparation.inf_eq_bot, IntermediateField.mem_bot] at hi
  obtain ⟨a,ha⟩ := hi
  exact real_not_mem_algebraicClosure piBridge.2 (ha ▸ a.property)

theorem explicit_mem : (explicitArgument : ℂ) ∈ composite Curves.periodField := by
  rw [explicitArgument, Complex.ofReal_add]
  apply add_mem
  · exact IntermediateField.subset_adjoin _ _ piBridge.1
  · exact (composite Curves.periodField).algebraMap_mem
      (⟨_,factorialOrbit⟩ : orbitField)

theorem explicit_outside : (explicitArgument : ℂ) ∉ orbitField := by
  intro h
  rw [explicitArgument, Complex.ofReal_add] at h
  apply pi_outside
  exact (add_sub_cancel_right (Real.pi : ℂ) (factorialSeries : ℂ)) ▸
    sub_mem h (show (factorialSeries : ℂ) ∈ orbitField from factorialOrbit)

end OrbitProof
