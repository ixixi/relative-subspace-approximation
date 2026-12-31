module

public import OrbitProof.Simultaneous.Box

/-! Normalize each numerator by the input height. A fixed integral dilation
removes the height threshold from the homogeneous bound. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Finset

variable {I D : Type} [Fintype I] [Fintype D]

/-- The numerator factors are divided by the common height. -/
def factors (A : Matrix I D ℝ) (S : Finset ℕ) (u : D → ℤ) (p : I → ℤ) :
    D ⊕ I ⊕ I → ℝ :=
  Sum.elim (fun j => out S (u j))
    (Sum.elim (fun i => out S (p i) / vecHeight u) (fun i => |residual A u p i|))

theorem height_one {u : D → ℤ} (hu : u ≠ 0) : 1 ≤ vecHeight u := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  apply le_trans _ (norm_le_vecHeight u j)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (show u j ≠ 0 from hj)

omit [Fintype I] in
theorem factors_nonneg (A : Matrix I D ℝ) (S : Finset ℕ) (u : D → ℤ) (p : I → ℤ)
    (j : D ⊕ I ⊕ I) : 0 ≤ factors A S u p j := by
  rcases j with j | i | i
  · exact zero_le_one.trans (out_ge_one _ _)
  · exact div_nonneg (zero_le_one.trans (out_ge_one _ _)) (Nat.cast_nonneg _)
  · exact abs_nonneg _

theorem scale_out (S : Finset ℕ) {k : ℕ} (hk : 0 < k) (z : ℤ) :
    out S (k * z) ≤ k * out S z := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hz : z = 0
  · simpa [hz, out] using hk'
  have hn := Int.natAbs_ne_zero.mpr hz
  have hkn : (k : ℤ) * z ≠ 0 := mul_ne_zero (by positivity) hz
  simp only [out, ite_eq_right hkn, ite_eq_right hz, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.cast_mul, Nat.factorization_mul hk.ne' hn, Finsupp.add_apply, pow_add, prod_mul_distrib]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity)
    (zero_lt_one.trans_le (denominator_ge_one S z.natAbs))
    (le_mul_of_one_le_left (zero_le_one.trans (denominator_ge_one _ _))
      (denominator_ge_one _ _))

theorem scale_height {k : ℕ} (hk : 0 < k) {u : D → ℤ} (hu : u ≠ 0) :
    vecHeight (fun j => (k : ℤ) * u j) = k * vecHeight u := by
  have hU := zero_lt_one.trans_le (height_one hu)
  apply le_antisymm
  · apply Products.height_le (by positivity)
    intro j
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, ← Int.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_vecHeight u j) (by positivity)
  · obtain ⟨j, hj⟩ := Products.height_eq hU
    have h := norm_le_vecHeight (fun j => (k : ℤ) * u j) j
    rwa [Int.norm_eq_abs, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast, hj] at h

omit [Fintype I] in
theorem scale_factors (A : Matrix I D ℝ) (S : Finset ℕ) {k : ℕ} (hk : 0 < k)
    {u : D → ℤ} (hu : u ≠ 0) (p : I → ℤ) (j : D ⊕ I ⊕ I) :
    factors A S (fun j => (k : ℤ) * u j) (fun i => (k : ℤ) * p i) j ≤
      k * factors A S u p j := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hU := zero_lt_one.trans_le (height_one hu)
  rcases j with j | i | i
  · exact scale_out S hk _
  · simp only [factors, Sum.elim_inr, Sum.elim_inl, scale_height hk hu]
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (scale_out _ hk _) (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) (zero_le_one.trans (out_ge_one _ _)))
      hU
    exact le_mul_of_one_le_left hU.le hk'
  · simp only [factors, Sum.elim_inr, residual, Int.cast_mul, Int.cast_natCast,
      mul_left_comm (A i _) (k : ℝ), ← mul_sum, ← mul_sub, abs_mul, Nat.abs_cast, le_refl]

theorem lower_large {A : Matrix I D ℝ} (h : Lower A) {S : Finset ℕ}
    (hS : ∀ r ∈ S, Nat.Prime r) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ (u : D → ℤ) (p : I → ℤ), 0 < vecHeight u → T ≤ vecHeight u →
      vecHeight u ^ (-ε) ≤ ∏ j, factors A S u p j := by
  obtain ⟨T, hT⟩ := h S hS ε hε
  refine ⟨T, fun u p hU ht => ?_⟩
  have hl := hT u p ht
  rw [sub_eq_add_neg, Real.rpow_add hU, Real.rpow_natCast, mul_comm] at hl
  rw [factors, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum_type, prod_div_distrib, prod_const,
    card_univ, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  exact (le_div_iff₀ (by positivity)).mpr hl

/-- All nonzero inputs, including those below the original threshold. The
loss is an additive constant on the logarithmic scale, uniform in the box. -/
theorem lower_all {A : Matrix I D ℝ} (h : Lower A) {S : Finset ℕ}
    (hS : ∀ r ∈ S, Nat.Prime r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (u : D → ℤ) (p : I → ℤ) (t : ℝ), u ≠ 0 → vecHeight u ≤ exp t →
      exp (-ε * t - C) ≤ ∏ j, factors A S u p j := by
  obtain ⟨T, hT⟩ := lower_large h hS hε
  obtain ⟨k, hk⟩ := exists_nat_gt (max T 0)
  have hk0 : (0 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  let L := (k : ℝ) ^ Fintype.card (D ⊕ I ⊕ I)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨log L + ε * log k, fun u p t hu ht => ?_⟩
  have hU := height_one hu
  let v := fun j => (k : ℤ) * u j
  let q := fun i => (k : ℤ) * p i
  have hv : vecHeight v = k * vecHeight u := scale_height hk1 hu
  have hl : (k : ℝ) ≤ vecHeight v := hv.symm ▸ le_mul_of_one_le_right hk0.le hU
  have hp := hk0.trans_le hl
  have hm := hT v q hp (((le_max_left _ _).trans_lt hk).le.trans hl)
  have hs : ∏ j, factors A S v q j ≤ L * ∏ j, factors A S u p j := by
    simpa [L, prod_mul_distrib] using
      (prod_le_prod₀ (s := univ) (fun j _ => factors_nonneg A S v q j)
        (fun j _ => scale_factors A S hk1 hu p j))
  apply le_of_mul_le_mul_left _ hL
  refine le_trans ?_ (hm.trans hs)
  rw [Real.rpow_def_of_pos hp, ← exp_log hL, ← exp_add, exp_le_exp, log_exp]
  have hh : log (vecHeight v) ≤ log k + t := by
    rw [hv, log_mul hk0.ne' (zero_lt_one.trans_le hU).ne']
    exact add_le_add_right ((log_le_iff_le_exp (zero_lt_one.trans_le hU)).mpr ht) _
  linarith [mul_le_mul_of_nonneg_left hh hε.le]

end OrbitProof.Simultaneous
