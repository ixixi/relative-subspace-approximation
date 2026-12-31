module

public import OrbitProof.Algebra.Specialize
public import OrbitProof.Nearest.Restriction

/-! A real two-plane cannot annul all coefficients of the test determinant. -/

@[expose] public noncomputable section

namespace OrbitProof.RealExample

open Matrix Products

/-- The quadratic family. -/
def twist {F : Type} [Field F] (x : F) : Matrix (Fin 2) (Fin 2) F :=
  !![x, -(x ^ 2); x ^ 2, x]

local notation "D" => Fin 2 ⊕ Fin 2
local notation "q₁" => (Sum.inl 0 : D)
local notation "q₂" => (Sum.inl 1 : D)
local notation "p₁" => (Sum.inr 0 : D)
local notation "p₂" => (Sum.inr 1 : D)

/-- A Plücker coordinate of the plane. -/
def minor (C : Matrix (D) (Fin 2) ℝ) (i j : D) : ℝ :=
  C i 0 * C j 1 - C i 1 * C j 0

theorem real_obstruction (C : Matrix (D) (Fin 2) ℝ) (hC : LinearIndependent ℝ C.col)
    (ha : minor C q₁ q₂ = 0) (hb : minor C p₁ p₂ = 0)
    (hc : minor C q₂ p₁ - minor C q₁ p₂ = 0)
    (hd : minor C q₁ q₂ + minor C q₁ p₁ + minor C q₂ p₂ = 0) : False := by
  have hrel : minor C q₁ q₂ * minor C p₁ p₂ - minor C q₁ p₁ * minor C q₂ p₂ +
      minor C q₁ p₂ * minor C q₂ p₁ = 0 := by
    unfold minor
    ring
  rw [ha, zero_add] at hd
  have h₂₄ := eq_neg_of_add_eq_zero_right hd
  have h₂₃ := sub_eq_zero.mp hc
  rw [ha, zero_mul, h₂₄, h₂₃, mul_neg, zero_sub, neg_neg, ← sq, ← sq] at hrel
  obtain ⟨h₁₃, h₁₄⟩ := sq_add_sq_eq_zero.mp hrel
  rw [h₁₄] at h₂₃
  rw [h₁₃, neg_zero] at h₂₄
  have hs (i j : D) : minor C i j = -minor C j i := by unfold minor; ring
  have hz (i j : D) : minor C i j = 0 := by
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
    all_goals first
      | assumption
      | rw [hs, show minor C _ _ = 0 from by assumption, neg_zero]
      | exact sub_eq_zero.mpr (mul_comm _ _)
  obtain ⟨f, hf⟩ := exists_full_col_minor hC
  apply hf
  rw [det_fin_two]
  exact hz (f 0) (f 1)

/-- The constant, linear, quadratic and quartic coefficients of the test. -/
theorem determinant {F T : Type} [Field F] [Field T] (χ : F →+* T) (ρ : ℂ →+* T) (x : F)
    (C : Matrix (D) (Fin 2) ℝ) :
    ((fromCols (twist x) (-1 : Matrix (Fin 2) (Fin 2) F)).map χ * C.map (onReal ρ) :
      Matrix (Fin 2) (Fin 2) T).det =
    onReal ρ (minor C p₁ p₂) +
      onReal ρ (minor C q₂ p₁ - minor C q₁ p₂) * χ x +
      onReal ρ (minor C q₁ q₂ + minor C q₁ p₁ + minor C q₂ p₂) * χ x ^ 2 +
      onReal ρ (minor C q₁ q₂) * χ x ^ 4 := by
  rw [det_fin_two]
  simp only [Nearest.error_entry, Fin.sum_univ_two]
  simp [twist, minor]
  ring

end OrbitProof.RealExample
