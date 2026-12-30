module

public import OrbitProof.Estimates.Rate
public import OrbitProof.Estimates.Arch

/-! # A uniform numerator estimate with no lower bound on the denominator -/

public section
namespace OrbitProof

open Filter Finset Real
open scoped Topology

variable {D A : Type} [Fintype D] [Fintype A]

private theorem row_error (x : D → ℤ) (c : D → A → ℂ) (l : D → ℂ) (u f : A → ℂ)
    (b d : ℂ) (he : ∀ j, ∑ a, c j a * u a = d * l j)
    {q : ℝ} (h : ∀ a, ‖f a / b - u a‖ ≤ q) :
    ‖(∑ j, (∑ a, c j a * f a) * (x j : ℂ)) / b - d * ∑ j, l j * (x j : ℂ)‖ ≤
      (∑ j, ∑ a, ‖c j a‖) * q * exp (scaleNat x) := by
  have hcoeff (j : D) : ‖(∑ a, c j a * f a) / b - d * l j‖ ≤ (∑ a, ‖c j a‖) * q := by
    rw [← he, sum_div, ← sum_sub_distrib, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [mul_div_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
  rw [sum_div, mul_sum, ← sum_sub_distrib, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [mul_div_right_comm, ← mul_assoc, ← sub_mul, norm_mul]
  exact mul_le_mul (hcoeff _) ((norm_complex_int_le _ _).trans (height_exp_scale _))
    (norm_nonneg _) ((norm_nonneg _).trans (hcoeff _))

theorem row_residual {a : ℕ → D → ℤ} (hN : Tendsto (fun n => (scaleNat (a n) : ℝ)) atTop atTop)
    (c : D → A → ℂ) (l : D → ℂ) (u : A → ℂ) (f : ℕ → A → ℂ) (b : ℕ → ℂ) (d : ℂ)
    (he : ∀ j, ∑ α, c j α * u α = d * l j)
    {w T : ℝ} (hw : w ≤ T)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
       ‖∑ j, l j * (a n j : ℂ)‖ ≤ exp ((1 - w + ε) * scaleNat (a n)))
    (ha : ∀ᶠ n in atTop, b n ≠ 0 ∧ ∀ α, ‖f n α / b n - u α‖ ≤ exp (-T * scaleNat (a n)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    ‖∑ j, (∑ α, c j α * f n α) * (a n j : ℂ)‖ ≤ ‖b n‖ * exp ((1 - w + ε) * scaleNat (a n)) := by
  let C := ∑ j, ∑ α, ‖c j α‖
  have hc : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  filter_upwards [ha, hr (ε/2) (by positivity), absorbFactor hN (half_pos hε) (C + ‖d‖)]
    with n hn hl hf
  rw [mul_comm, ← div_le_iff₀ (norm_pos_iff.mpr hn.1), ← norm_div]
  have hq := row_error (a n) c l u (f n) (b n) d he hn.2
  refine (norm_le_norm_sub_add _ (d * ∑ j, l j * (a n j : ℂ))).trans ?_
  rw [norm_mul]
  apply (add_le_add hq (mul_le_mul_of_nonneg_left hl (norm_nonneg _))).trans
  rw [mul_assoc, ← exp_add]
  have hh : -T * (scaleNat (a n) : ℝ) + scaleNat (a n) ≤
      (1 - w + ε / 2) * scaleNat (a n) := by
    linarith [mul_le_mul_of_nonneg_right (show w ≤ T + ε/2 by linarith)
      (Nat.cast_nonneg (α := ℝ) (scaleNat (a n)))]
  refine (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) hc) le_rfl).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hf (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; congr 1; ring

end OrbitProof
