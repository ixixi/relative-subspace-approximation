module

public import OrbitProof.Orbit.Factorial.Series

/-!
# Cutting the factorial series at two scales

For fixed precision and height parameters there is eventually room for at
most one exponent between the two cutoffs.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Filter NumberField

theorem exists_factorial_gt (x : ℝ) : ∃ j : ℕ, x < ((j+1).factorial : ℝ) := by
  obtain ⟨j, hj⟩ := exists_nat_gt x
  exact ⟨j, hj.trans_le (by exact_mod_cast (Nat.le_succ j).trans (Nat.self_le_factorial _))⟩

/-- Number of positive-index terms through the given factorial exponent. -/
def factCut (x : ℝ) : ℕ := Nat.find (exists_factorial_gt x)

theorem factCut_next (x : ℝ) : x < ((factCut x + 1).factorial : ℝ) :=
  Nat.find_spec (exists_factorial_gt x)

theorem factCut_prev {x : ℝ} (hx : 1 ≤ x) : ((factCut x).factorial : ℝ) ≤ x := by
  cases he : factCut x with
  | zero => simpa using hx
  | succ j =>
    have h : j < Nat.find (exists_factorial_gt x) := by
      change j < factCut x
      omega
    exact le_of_not_gt (Nat.find_min (exists_factorial_gt x) h)

theorem factCut_atTop : Tendsto factCut atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (j.factorial : ℝ)] with x hx
  by_contra! h
  have h' := Nat.factorial_le (Nat.succ_le_of_lt h)
  exact (factCut_next x).not_ge ((show _ ≤ (j.factorial : ℝ) by exact_mod_cast h').trans hx)

theorem factCut_skip {σ : ℝ} (hσ : 0 < σ) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, (A + 2) * N < ((factCut (σ * N) + 2).factorial : ℝ) := by
  have h := factCut_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hσ)
  filter_upwards [((tendsto_natCast_atTop_atTop.comp h).const_mul_atTop hσ).eventually_ge_atTop
    (A + 2)] with N hN
  let j := factCut (σ * N)
  change A + 2 ≤ σ * (j : ℝ) at hN
  rw [mul_comm σ] at hN
  change _ < ((j+2).factorial : ℝ)
  rw [Nat.factorial_succ, Nat.cast_mul]
  calc
    _ ≤ (j : ℝ) * σ * N := mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ ((j+2 : ℕ) : ℝ) * (σ * N) := by rw [mul_assoc]; gcongr; omega
    _ < _ := mul_lt_mul_of_pos_left (factCut_next _) (by positivity)

theorem factCut_height {x : ℝ} (hx : 1 ≤ x) :
    absLogHeight₁ (factSum (factCut x) : ℂ) ≤ Real.log 10 * x :=
  (factSum_height _).trans <| by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (factCut_prev hx) (Real.log_nonneg (by norm_num))

theorem fact_term_aux (n : ℕ) :
    IsAuxUnit 10 (((10 : ℂ)^n)⁻¹) ∧
    absLogHeight₁ (((10 : ℂ)^n)⁻¹) ≤ (n : ℝ) * Real.log 10 := by
  constructor
  · refine ⟨inv_ne_zero (pow_ne_zero _ (by norm_num)), n, ?_, ?_⟩
    · norm_num [mul_inv_cancel₀]
      exact isIntegral_one
    · norm_num
      have h : IsIntegral ℤ (10 : ℂ) := by
        simpa using (isIntegral_natCast (R := ℤ) (B := ℂ) 10)
      exact (h.pow n).mul (h.pow n)
  · have h := decimal_height 1 (10 ^ n) (by positivity) (by exact Nat.one_le_pow n 10 (by decide))
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_div, Real.log_pow] at h
    exact h

theorem factSum_accurate (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, (A + 2) * N < ((j+1).factorial : ℝ) →
      ‖(factSum j : ℂ) - (factorialSeries : ℂ)‖ ≤ Real.exp (-A * N) := by
  filter_upwards [exp_reserve A 2] with N hN j hj
  rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (factSum_error j).1]
  refine (factSum_error j).2.le.trans (le_trans ?_ hN)
  rw [div_eq_mul_inv, ← Real.exp_log (by positivity : 0 < (10 : ℝ) ^ _), ← Real.exp_neg,
    Real.log_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have ht : 1 ≤ Real.log 10 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (j+1).factorial)
  linarith [Nat.cast_nonneg (α := ℝ) N]

end OrbitProof
