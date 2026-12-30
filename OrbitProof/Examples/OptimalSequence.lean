module

public import OrbitProof.Examples.BoxSequence

/-! Sharpness of all integer exponents along a single sequence of box differences. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Approx

variable {n m : ℕ}

namespace Approx

variable {X : Matrix (Fin n) (Fin m) ℝ}

/-- The threshold precedes both integer vectors and the choice of a factor. -/
theorem growth_threshold (hx : Lower X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), T ≤ vecHeight q →
      (∀ i, |error X q p i| ≤ 1) →
      (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 →
      1 < vecHeight q ∧
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) ≤
        numeratorCost X ^ (m+n) * vecHeight q ^ n ∧
      vecHeight q ^ ((m : ℝ) + n - δ) ≤ ∏ a, factor q p a ∧
      ∀ a, vecHeight q ^ (1 - δ) ≤ factor q p a ∧
        factor q p a ≤ vecHeight q ^ (1 + δ) := by
  obtain ⟨T,hT⟩ := hx _ (half_pos hδ)
  obtain ⟨U,hU⟩ := absorb (half_pos hδ) (numeratorCost X ^ (m+n))
  obtain ⟨V,hV⟩ := absorb hδ (numeratorCost X)
  refine ⟨max (max T U) (max 2 V),?_⟩
  intro q p hB he hD
  obtain ⟨⟨ht,hu⟩,h2,hv⟩ := (show (T ≤ vecHeight q ∧ U ≤ vecHeight q) ∧
    2 ≤ vecHeight q ∧ V ≤ vecHeight q by simpa [max_le_iff] using hB)
  have hH1 : 1 < vecHeight q := by linarith
  have hH := zero_lt_one.trans hH1
  have hq : q ≠ 0 := by
    intro e
    simp [e, vecHeight] at hH1
  have hL := hT q p ht
  refine ⟨hH1,?_,?_,?_⟩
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
  refine ⟨?_,(factor_bound hq he a).trans ?_⟩
  · apply le_of_mul_le_mul_left _ (pow_pos (cost_pos X) (m+n))
    apply le_trans _ (factor_lower hq he hD hL a)
    calc
      _ ≤ vecHeight q ^ (δ/2) * vecHeight q ^ (1-δ) :=
        mul_le_mul_of_nonneg_right (hU _ hu).le (by positivity)
      _ = _ := by rw [← Real.rpow_add hH]; ring_nf
  · rw [add_comm, Real.rpow_add hH, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hV _ hv).le hH.le

/-- Every pair beyond one common threshold satisfies both strict estimates. -/
theorem optimal_threshold (hx : Lower X) {δ η c : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (hc : c < 1) :
    ∃ T : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), T ≤ vecHeight q →
      (∀ i, |error X q p i| ≤ 1) →
      (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 →
      1 < vecHeight q ∧
      vecHeight q ^ ((m : ℝ) + n - δ) ≤ ∏ a, factor q p a ∧
      (∀ a, vecHeight q ^ (1 - δ) ≤ factor q p a ∧
        factor q p a ≤ vecHeight q ^ (1 + δ)) ∧
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) <
        vecHeight q ^ ((n : ℝ) + η) ∧
      ∀ a, factor q p a ^ c * rest X q p a < vecHeight q ^ ((n : ℝ) - (1-c)/4) := by
  let θ := min η ((1-c)/4)
  have hθ : 0 < θ := lt_min hη (by linarith)
  obtain ⟨T,hT⟩ := absorb hθ (numeratorCost X ^ (m+n))
  obtain ⟨U,hU⟩ := growth_threshold hx hδ
  obtain ⟨V,hV⟩ := growth_threshold hx (show 0 < (1:ℝ)/2 by norm_num)
  refine ⟨max T (max U V),?_⟩
  intro q p hB he hD
  obtain ⟨ht,hu,hv⟩ := (show T ≤ vecHeight q ∧ U ≤ vecHeight q ∧ V ≤ vecHeight q by
    simpa [max_le_iff] using hB)
  obtain ⟨hH,hprod,hall,ha⟩ := hU q p hu he hD
  obtain ⟨_,_,_,hf⟩ := hV q p hv he hD
  have h0 := zero_lt_one.trans hH
  have hlt : (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error X q p i|) <
      vecHeight q ^ ((n : ℝ) + θ) := by
    rw [add_comm, Real.rpow_add h0, Real.rpow_natCast]
    exact hprod.trans_lt (mul_lt_mul_of_pos_right (hT _ ht) (by positivity))
  refine ⟨hH,hall,ha,hlt.trans_le
    (Real.rpow_le_rpow_of_exponent_le hH.le (add_le_add_right (min_le_left ..) _)),?_⟩
  intro a
  have ha := zero_lt_one.trans_le (factor_ge_one q p a)
  calc
    _ = factor q p a ^ (c-1) * (factor q p a * rest X q p a) := by
      rw [← mul_assoc, ← Real.rpow_add_one ha.ne', sub_add_cancel]
    _ < factor q p a ^ (c-1) * (vecHeight q ^ ((n : ℝ) + θ)) :=
      mul_lt_mul_of_pos_left (by rwa [combine]) (by positivity)
    _ ≤ (vecHeight q ^ (1-(1:ℝ)/2)) ^ (c-1) * (vecHeight q ^ ((n : ℝ) + θ)) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) (hf a).1 (by linarith)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul h0.le, ← Real.rpow_add h0]
      apply Real.rpow_le_rpow_of_exponent_le hH.le
      linarith [show θ ≤ (1-c)/4 from min_le_right ..]

/-- Any sequence of box differences works. The index can depend on the
three exponents, and is uniform over all numerators and denominators. -/
theorem optimal_along (hx : Lower X) (hn : 0 < n) (hm : 0 < m)
    {q : ℕ → Fin m → ℤ} {p : ℕ → Fin n → ℤ} (hq : ∀ r, q r ≠ 0)
    (hb : ∀ r, vecHeight (q r) ≤ ((r : ℝ) + 1) ^ n)
    (he : ∀ r i, |error X (q r) (p r) i| < (((r : ℝ) + 1) ^ m)⁻¹) :
    Tendsto (fun r => vecHeight (q r)) atTop atTop ∧
    ∀ δ η c : ℝ, 0 < δ → 0 < η → c < 1 → ∀ᶠ r in atTop,
      let H := vecHeight (q r)
      1 < H ∧ H ^ ((m : ℝ) + n - δ) ≤ ∏ a, factor (q r) (p r) a ∧
      (∀ a, H ^ (1 - δ) ≤ factor (q r) (p r) a ∧ factor (q r) (p r) a ≤ H ^ (1 + δ)) ∧
      (∏ j, out ∅ (q r j)) * (∏ i, out ∅ (p r i)) * (∏ i, |error X (q r) (p r) i|) <
        H ^ ((n : ℝ) + η) ∧
      ∀ a, factor (q r) (p r) a ^ c * rest X (q r) (p r) a < H ^ ((n : ℝ) - (1-c)/4) := by
  have ht := box_limit (hx.nonresonant hn) hm hq (p := p) (fun r i => (he r i).le)
  refine ⟨ht,?_⟩
  intro δ η c hδ hη hc
  obtain ⟨T,hT⟩ := optimal_threshold hx hδ hη hc
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with r hr
  obtain ⟨_,h1,hD,_⟩ := box_product hn (hq r) (by simp) (hb r) (he r)
  exact hT _ _ hr h1 hD

end Approx

/-- Choose one pair for each positive box parameter before specifying any
of the exponents. Every modified product uses these same pairs. -/
theorem optimal_sequence {Ω : IntermediateField k ℂ} (hΩ : ST Ω)
    {X : Matrix (Fin n) (Fin m) (composite Ω)}
    (hX : R0 X) (hr : ∀ i j, (X i j : ℂ).im = 0) (hn : 0 < n) (hm : 0 < m) :
    let Y := X.map fun t => (t : ℂ).re
    ∃ (q : ℕ → Fin m → ℤ) (p : ℕ → Fin n → ℤ),
      Tendsto (fun r => vecHeight (q r)) atTop atTop ∧
      (∀ r : ℕ, let L := (r : ℝ) + 1
                let H := vecHeight (q r)
                q r ≠ 0 ∧ 1 ≤ H ∧ H ≤ L ^ n ∧
                (∀ i, 0 < |error Y (q r) (p r) i| ∧ |error Y (q r) (p r) i| < (L ^ m)⁻¹) ∧
                (L ^ m)⁻¹ ≤ H ^ (-(m : ℝ)/n) ∧
                (∏ i, |error Y (q r) (p r) i|) * H ^ m ≤ 1 ∧
                (∏ j, out ∅ (q r j)) * (∏ i, out ∅ (p r i)) * (∏ i, |error Y (q r) (p r) i|) ≤
                  numeratorCost Y ^ (m+n) * H ^ n ∧
                ∀ a, factor (q r) (p r) a ≤ numeratorCost Y * H) ∧
      ∀ δ η c : ℝ, 0 < δ → 0 < η → c < 1 → ∀ᶠ r in atTop,
        let H := vecHeight (q r)
        1 < H ∧ H ^ ((m : ℝ) + n - δ) ≤ ∏ a, factor (q r) (p r) a ∧
        (∀ a, H ^ (1 - δ) ≤ factor (q r) (p r) a ∧ factor (q r) (p r) a ≤ H ^ (1 + δ)) ∧
        (∏ j, out ∅ (q r j)) * (∏ i, out ∅ (p r i)) * (∏ i, |error Y (q r) (p r) i|) <
          H ^ ((n : ℝ) + η) ∧
        ∀ a, factor (q r) (p r) a ^ c * rest Y (q r) (p r) a < H ^ ((n : ℝ) - (1-c)/4) := by
  intro Y
  choose q p hq hb he using (fun r : ℕ => square_boxes Y hm (r+1) (Nat.succ_pos _))
  push_cast at hb he
  have hy : Lower Y := shift_lower (F := composite Ω) (e := (composite Ω).val.toRingHom)
    (X := X) (R0.shift (X := X) hΩ hX hr)
  obtain ⟨ht,ha⟩ := optimal_along hy hn hm (p := p) hq hb he
  refine ⟨q,p,ht,?_,ha⟩
  intro r
  obtain ⟨hL,_,hD,hP,hf⟩ := box_product hn (hq r) (by simp) (hb r) (he r)
  exact ⟨hq r,height_pos (hq r),hb r,
    fun i => ⟨abs_pos.mpr (hX.single_error hr (hq r) (p r) i),he r i⟩,hL,hD,hP,hf⟩

end OrbitProof
