module

public import OrbitProof.Examples.Applications

/-! Height and error bounds for arbitrary choices of box differences. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

variable {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}

/-- The index starts at zero, so the box parameter runs through all positive integers. -/
theorem box_limit (hx : Nonresonant X) {b : ℕ} (hb : 0 < b)
    {q : ℕ → Fin m → ℤ} {p : ℕ → Fin n → ℤ} (hq : ∀ r, q r ≠ 0)
    (he : ∀ r i, |error X (q r) (p r) i| ≤ (((r : ℝ) + 1) ^ b)⁻¹) :
    Tendsto (fun r => vecHeight (q r)) atTop atTop := by
  have hL : Tendsto (fun r : ℕ => (r : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun r : ℕ => (((r : ℝ) + 1) ^ b)⁻¹) atTop (nhds 0) :=
    ((tendsto_pow_atTop hb.ne').comp hL).inv_tendsto_atTop
  apply escape hx hq (v := p)
  intro i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun r => he r i) ht

theorem box_product {q : Fin m → ℤ} {p : Fin n → ℤ} {L : ℝ} (hn : 0 < n)
    (hq : q ≠ 0) (hL : 1 ≤ L) (hH : vecHeight q ≤ L ^ n)
    (he : ∀ i, |error X q p i| < (L ^ m)⁻¹) :
    (L ^ m)⁻¹ ≤ vecHeight q ^ (-(m : ℝ)/n) ∧
    (∀ i, |error X q p i| ≤ 1) ∧
    (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 ∧
    (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) ≤
      numeratorCost X ^ (m+n) * vecHeight q ^ n ∧
    ∀ a, factor q p a ≤ numeratorCost X * vecHeight q := by
  have hp := zero_lt_one.trans_le (height_pos hq)
  have hl := zero_lt_one.trans_le hL
  have he' (i) := (he i).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hD : (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 := by
    calc
      _ ≤ (∏ _ : Fin n, (L ^ m)⁻¹) * (L ^ n) ^ m :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (he i).le))
          (pow_le_pow_left₀ hp.le hH _) (by positivity) (by positivity)
      _ = 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
          ← pow_mul, mul_comm m n, inv_mul_cancel₀ (by positivity)]
  refine ⟨?_,he',hD,?_,factor_bound hq he'⟩
  · apply le_trans _ (Real.rpow_le_rpow_of_nonpos hp hH (show -(m:ℝ)/n ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))
    rw [← Real.rpow_natCast L n, ← Real.rpow_mul hl.le,
      mul_div_cancel₀ _ (by positivity), Real.rpow_neg hl.le, Real.rpow_natCast]
  · rw [← factor_prod]
    exact product_bound hq hD _ (fun _ => zero_le_one.trans (factor_ge_one ..)) (factor_bound hq he')

end OrbitProof.Approx
