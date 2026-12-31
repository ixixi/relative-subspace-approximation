module

public import OrbitProof.RealExample.Minors
public import OrbitProof.RealExample.Power
public import OrbitProof.RealPlanes.Formal

/-! The formal real-plane test for the quadratic family. -/

public noncomputable section

namespace OrbitProof.RealExample

open Matrix Products

/-- Extract all four coefficients, including the contribution of the
upper minor to the quadratic coefficient. -/
theorem four_coefficients {T : Type} [Field T] (ρ : ℂ →+* T) {t : T}
    (ht : letI := ρ.toAlgebra; Transcendental ℂ t)
    {a b c d : ℝ}
    (h : onReal ρ a + onReal ρ b * t + onReal ρ c * t ^ 2 + onReal ρ d * t ^ 4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let := ρ.toAlgebra
  have hp : LinearIndependent ℂ (fun i : Fin 5 => t ^ i.val) :=
    ((powers_iff t).mp ht).comp Fin.val Fin.val_injective
  let v : Fin 5 → ℂ := ![(a : ℂ), (b : ℂ), (c : ℂ), 0, (d : ℂ)]
  have he : ∑ i : Fin 5, v i • t ^ i.val = 0 := by
    rw [Fin.sum_univ_five]
    change (a : ℂ) • t ^ 0 + (b : ℂ) • t ^ 1 + (c : ℂ) • t ^ 2 +
      (0 : ℂ) • t ^ 3 + (d : ℂ) • t ^ 4 = 0
    rw [zero_smul, add_zero, pow_zero, pow_one]
    simp only [Algebra.smul_def, mul_one]
    exact h
  have hv := Fintype.linearIndependent_iff.mp hp v he
  exact ⟨Complex.ofReal_eq_zero.mp (hv 0), Complex.ofReal_eq_zero.mp (hv 1),
    Complex.ofReal_eq_zero.mp (hv 2), Complex.ofReal_eq_zero.mp (hv 4)⟩

variable {Ω : IntermediateField k ℂ}

local instance (priority := high) instFormalReal (Ω : IntermediateField k ℂ) :
    Field (FormalField Ω) := FractionRing.field _

/-- The real test holds for every parameter outside the perturbation field. -/
theorem real_test (h : Ω.LinearDisjoint orbitField) {x : composite Ω} (hx : (x : ℂ) ∉ orbitField) :
    FR h (twist x) := by
  intro C hC hzero
  unfold errorMatrix at hzero
  rw [determinant] at hzero
  obtain ⟨hb, hc, hd, ha⟩ := four_coefficients _ (sharp_transcendental h hx) hzero
  exact real_obstruction C hC ha hb hc hd

end OrbitProof.RealExample
