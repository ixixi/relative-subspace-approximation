module

public import OrbitProof.Examples.Factors

/-! Sharpness of the product exponent and every individual integer exponent. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

variable {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}

/-- A common threshold for absorbing fixed constants in positive exponent margins. -/
theorem absorb {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ T : ℝ, ∀ H ≥ T, K < H ^ δ :=
  eventually_atTop.mp ((tendsto_rpow_atTop hδ).eventually (eventually_gt_atTop K))

theorem growth (hx : Lower X) (hn : 0 < n) (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ 1 < vecHeight q ∧ B ≤ vecHeight q ∧
      (∀ i, |error X q p i| ≤ 1) ∧
      (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 ∧
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) ≤
        numeratorCost X ^ (m+n) * vecHeight q ^ n ∧
      vecHeight q ^ ((m : ℝ) + n - δ) ≤ ∏ a, factor q p a ∧
      ∀ a, vecHeight q ^ (1 - δ) ≤ factor q p a ∧
        factor q p a ≤ numeratorCost X * vecHeight q := by
  obtain ⟨T,hT⟩ := hx _ (half_pos hδ)
  obtain ⟨U,hU⟩ := absorb (half_pos hδ) (numeratorCost X ^ (m+n))
  obtain ⟨q,p,hq,hB,he,hD⟩ := dirichlet (hx.nonresonant hn) hm (max (max T U) (max 2 B))
  obtain ⟨⟨ht,hu⟩,h2,hb⟩ := (show (T ≤ vecHeight q ∧ U ≤ vecHeight q) ∧
    2 ≤ vecHeight q ∧ B ≤ vecHeight q by simpa [max_le_iff] using hB)
  have hH := zero_lt_one.trans_le (height_pos hq)
  have hH1 : 1 < vecHeight q := by linarith
  have hL := hT q p ht
  refine ⟨q,p,hq,hH1,hb,he,hD,?_,?_,?_⟩
  · rw [← factor_prod]
    exact product_bound hq hD _ (fun _ => zero_le_one.trans (factor_ge_one ..)) (factor_bound hq he)
  · calc
      _ ≤ vecHeight q ^ ((n : ℝ) - δ/2 + m) :=
        Real.rpow_le_rpow_of_exponent_le hH1.le (by linarith)
      _ ≤ _ := by
        rw [Real.rpow_add hH, Real.rpow_natCast]
        apply (mul_le_mul_of_nonneg_right hL (pow_nonneg hH.le _)).trans
        rw [← factor_prod, mul_assoc]
        exact mul_le_of_le_one_right
          (Finset.prod_nonneg fun _ _ => zero_le_one.trans (factor_ge_one ..)) hD
  intro a
  refine ⟨?_,factor_bound hq he a⟩
  apply le_of_mul_le_mul_left _ (pow_pos (cost_pos X) (m+n))
  apply le_trans _ (factor_lower hq he hD hL a)
  calc
    _ ≤ vecHeight q ^ (δ/2) * vecHeight q ^ (1-δ) :=
      mul_le_mul_of_nonneg_right (hU _ hu).le (by positivity)
    _ = _ := by rw [← Real.rpow_add hH]; ring_nf

/-- Even with no primes removed, the same witnesses invalidate a stronger right hand
side and a decrease in the exponent of any one of the integer factors. -/
theorem optimal (hx : Lower X) (hn : 0 < n) (hm : 0 < m) {η c : ℝ} (hη : 0 < η)
    (hc : c < 1) (B : ℝ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ B ≤ vecHeight q ∧
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) <
        vecHeight q ^ ((n : ℝ) + η) ∧
      ∀ a, factor q p a ^ c * rest X q p a < vecHeight q ^ ((n : ℝ) - (1-c)/4) := by
  let δ := min η ((1-c)/4)
  have hδ : 0 < δ := lt_min hη (by linarith)
  obtain ⟨T,hT⟩ := absorb hδ (numeratorCost X ^ (m+n))
  obtain ⟨q,p,hq,hH,hB,_,_,hprod,_,hf⟩ := growth hx hn hm (show 0 < (1:ℝ)/2 by norm_num) (max T B)
  have h0 := zero_lt_one.trans hH
  have hlt : (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) <
      vecHeight q ^ ((n : ℝ) + δ) := by
    rw [add_comm, Real.rpow_add h0, Real.rpow_natCast]
    exact hprod.trans_lt (mul_lt_mul_of_pos_right (hT _ (max_le_iff.mp hB).1) (by positivity))
  refine ⟨q,p,hq,(max_le_iff.mp hB).2,hlt.trans_le
    (Real.rpow_le_rpow_of_exponent_le hH.le (add_le_add_right (min_le_left ..) _)),?_⟩
  intro a
  have ha := zero_lt_one.trans_le (factor_ge_one q p a)
  calc
    _ = factor q p a ^ (c-1) * (factor q p a * rest X q p a) := by
      rw [← mul_assoc, ← Real.rpow_add_one ha.ne', sub_add_cancel]
    _ < factor q p a ^ (c-1) * (vecHeight q ^ ((n : ℝ) + δ)) :=
      mul_lt_mul_of_pos_left (by rwa [combine]) (by positivity)
    _ ≤ (vecHeight q ^ (1-(1:ℝ)/2)) ^ (c-1) * (vecHeight q ^ ((n : ℝ) + δ)) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) (hf a).1 (by linarith)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le hH.le
      linarith [show δ ≤ (1-c)/4 from min_le_right ..]

end OrbitProof.Approx
