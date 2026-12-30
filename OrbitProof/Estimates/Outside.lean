module

public import OrbitProof.Estimates.WeightSpec

/-! # The prime-to-S factor and the coordinate exponents -/

public section
namespace OrbitProof

open Filter Finset Real
open scoped Topology Classical

theorem norm_int_natAbs (a : ℤ) : ‖a‖ = (a.natAbs : ℝ) := by
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  simp

theorem denominator_ge_one (S : Finset ℕ) (n : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) := by
  apply one_le_prod₀
  intro p _
  by_cases hp : p = 0
  · simp [hp]
  · exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)

theorem out_ge_one (S : Finset ℕ) (a : ℤ) : 1 ≤ out S a := by
  by_cases ha : a = 0
  · simp [out, ha]
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have he : (∏ p ∈ S ∪ a.natAbs.factorization.support, p ^ (a.natAbs.factorization p)) =
      a.natAbs := by
    apply Eq.trans _ (Nat.prod_factorization_pow_eq_self hn)
    symm
    apply prod_subset subset_union_right
    intro p _ hp
    simp only [Finsupp.notMem_support_iff.mp hp, pow_zero]
  have hd : (∏ p ∈ S, p ^ (a.natAbs.factorization p)) ∣ a.natAbs :=
    (prod_dvd_prod_of_subset S (S ∪ a.natAbs.factorization.support)
      (fun p => p ^ (a.natAbs.factorization p)) subset_union_left).trans (dvd_of_eq he)
  rw [out, ite_eq_right ha, one_le_div (zero_lt_one.trans_le (denominator_ge_one _ _))]
  exact_mod_cast Nat.le_of_dvd hn.bot_lt hd

theorem out_le (S : Finset ℕ) {a : ℤ} (ha : a ≠ 0) : out S a ≤ ‖a‖ := by
  rw [out, ite_eq_right ha, norm_int_natAbs]
  exact div_le_self (Nat.cast_nonneg _) (denominator_ge_one _ _)

variable {D I F : Type} [Fintype D] [Field F]

theorem norm_le_vecHeight (a : D → ℤ) (j : D) : ‖a j‖ ≤ vecHeight a := by
  rw [vecHeight, norm_int_natAbs]
  exact_mod_cast le_sup (f := fun i => (a i).natAbs) (mem_univ j)

variable {e : F →+* ℂ} {S : Finset ℕ} {a : ℕ → D → ℤ} {a₀ : D → ℝ}
    {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ}

theorem WeightData.bounds (h : WeightData e S a a₀ L w t β) (j : D) :
    0 ≤ β j ∧ β j ≤ t j ∧ t j ≤ 1 := by
  have hH : ∀ᶠ n in atTop, 0 < log (vecHeight (a n)) :=
    (h.large.eventually (eventually_gt_atTop 1)).mono fun n hn => log_pos hn
  refine ⟨ge_of_tendsto (h.outside j) ?_,
    le_of_tendsto_of_tendsto (h.outside j) (h.size j) ?_, le_of_tendsto (h.size j) ?_⟩
  · exact hH.mono fun _ hn => div_nonneg (log_nonneg (out_ge_one _ _)) hn.le
  · filter_upwards [hH] with n hn
    apply div_le_div_of_nonneg_right _ hn.le
    by_cases hn' : a n j = 0
    · simp [hn', out]
    · exact log_le_log (zero_lt_one.trans_le (out_ge_one _ _)) (out_le _ hn')
  · filter_upwards [hH] with n hn
    rw [div_le_one hn]
    by_cases hn' : a n j = 0
    · simpa [hn'] using hn.le
    · exact log_le_log (norm_pos_iff.mpr hn') (norm_le_vecHeight _ _)

end OrbitProof
