module

public import OrbitProof.Examples.Optimal
public import OrbitProof.Examples.PowerData

/-! Aspect ratio and height control for two-column approximations. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

variable {x : ℝ}

theorem aspect {M K L : ℝ} (hM : 1 < M) (hk : 0 < K) (hl : 1 ≤ L)
    (h : M ^ ((1:ℝ)-1/4) ≤ K * M ^ 3 * (L ^ 4)⁻¹)
    (hK : K < M ^ ((8:ℝ)/3-9/4)) :
    L ^ ((16:ℝ)/9) ≤ K ^ ((4:ℝ)/9) * M ∧ L ≤ M ^ ((2:ℝ)/3) := by
  have hm := zero_lt_one.trans hM
  have hL := zero_lt_one.trans_le hl
  have h4 : L ^ 4 ≤ K * M ^ ((9:ℝ)/4) := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm] at h
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm ((1:ℝ)-1/4))
    rw [mul_assoc, ← Real.rpow_add hm, show (9:ℝ)/4+(1-1/4) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    exact h
  constructor
  · have h' := Real.rpow_le_rpow (by positivity) h4 (show 0 ≤ (4:ℝ)/9 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, Real.mul_rpow hk.le (by positivity),
        ← Real.rpow_mul hm.le, show (9:ℝ)/4*(4/9) = 1 by norm_num, Real.rpow_one] at h'
    norm_num at h' ⊢
    exact h'
  · apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
    apply h4.trans
    calc
      _ ≤ M ^ ((8:ℝ)/3-9/4) * M ^ ((9:ℝ)/4) :=
        mul_le_mul_of_nonneg_right hK.le (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hm, ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
        norm_num

theorem height_pair (q : Fin 2 → ℤ) :
    vecHeight q = max |(q 0 : ℝ)| |(q 1 : ℝ)| := by
  simp [vecHeight, Finset.univ_fin2, Nat.cast_max]

theorem skew_boxes (hx : Lower (powerMatrix x 2)) (B : ℝ) :
    ∃ (L : ℕ) (q : Fin 2 → ℤ) (p : Fin 1 → ℤ),
      let M := vecHeight q
      1 ≤ (L : ℝ) ∧ 1 < M ∧ B ≤ M ∧ M ≤ (L : ℝ) ^ 3 ∧
      (L : ℝ) ^ ((16:ℝ)/9) ≤ numeratorCost (powerMatrix x 2) ^ ((4:ℝ)/9) * M ∧
      M = |(q 0 : ℝ)| ∧ |(q 1 : ℝ)| ≤ (L : ℝ) ∧
      (L : ℝ) ≤ M ^ ((2:ℝ)/3) ∧ |error (powerMatrix x 2) q p 0| ≤ ((L : ℝ) ^ 4)⁻¹ := by
  let X := powerMatrix x 2
  let K := numeratorCost X
  have hk : 0 < K := cost_pos X
  obtain ⟨T,hT⟩ := hx (1/4) (by norm_num)
  obtain ⟨U,hU⟩ := absorb (show 0 < (8:ℝ)/3-9/4 by norm_num) K
  have hc (L : ℕ) (_ : 0 < L) : (L ^ 4) ^ 1 < ∏ j, (![L^3,L] j + 1) := by
    rw [Fin.prod_univ_two]
    simp
    nlinarith [Nat.zero_le (L^3)]
  obtain ⟨L,q,p,hl,hq,ht,hb,he⟩ := box_escape (hx.nonresonant (by decide))
    (B := fun L => ![L^3,L]) (by decide : 0 < 4) hc (max (max T U) (max B 2))
  let M := vecHeight q
  obtain ⟨⟨ht',hu⟩,hB,h2⟩ := (show (T ≤ M ∧ U ≤ M) ∧ B ≤ M ∧ 2 ≤ M by
    simpa [max_le_iff] using ht)
  have hM : 1 < M := by linarith
  have hm := zero_lt_one.trans hM
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hh : |(q 1 : ℝ)| ≤ (L : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (show (q 1).natAbs ≤ L from hb 1)
  have ha := hT q p ht'
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Nat.cast_one] at ha
  have hp : out ∅ (p 0) ≤ K * M :=
    numerator_bound hq 0 ((he 0).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))
  have h' : M ^ ((1:ℝ)-1/4) ≤ K * M ^ 3 * ((L:ℝ) ^ 4)⁻¹ := by
    apply ha.trans
    rw [show K * M ^ 3 = M ^ 2 * (K * M) by ring]
    exact mul_le_mul (mul_le_mul (denominator_product q hq) hp (out_empty_pos _).le
      (pow_nonneg hm.le _)) (he 0).le (abs_nonneg _) (by positivity)
  obtain ⟨h16,h23⟩ := aspect hM hk hL h' (hU _ hu)
  have hsmall : |(q 1 : ℝ)| < M :=
    (hh.trans h23).trans_lt (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hM (show (2:ℝ)/3 < 1 by norm_num))
  have hmain : M = |(q 0 : ℝ)| := by
    have h' : M = max |(q 0 : ℝ)| |(q 1 : ℝ)| := height_pair _
    rw [h'] at hsmall
    exact h'.trans (max_eq_left ((lt_max_iff.mp hsmall).resolve_right (lt_irrefl _)).le)
  refine ⟨L,q,p,hL,hM,hB,?_,h16,hmain,hh,h23,(he 0).le⟩
  change M ≤ _
  rw [hmain, ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (show (q 0).natAbs ≤ L ^ 3 from hb 0)

end OrbitProof.Approx
