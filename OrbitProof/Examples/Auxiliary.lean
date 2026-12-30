module

public import OrbitProof.Examples.Rectangle

/-! The auxiliary-coordinate cost and the endpoint of its allowed range. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

theorem skew_product {K M L c : ℝ} (hk : 0 < K) (hm : 0 < M) (hl : 0 < L)
    (hML : M ≤ L ^ 3) (hc : c < 1) :
    K * M ^ 2 * L ^ c * (L ^ 4)⁻¹ ≤ K * M ^ (1-(1-c)/3) := by
  have h : L ^ (c-4) ≤ M ^ ((c-4)/3) := by
    apply le_trans _ (Real.rpow_le_rpow_of_nonpos hm hML (show (c-4)/3 ≤ 0 by linarith))
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    apply le_of_eq
    congr 1
    push_cast
    ring
  calc
    _ = K * M ^ 2 * L ^ (c-4) := by rw [mul_assoc, Real.rpow_sub hl]; norm_num [div_eq_mul_inv]
    _ ≤ K * M ^ 2 * M ^ ((c-4)/3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hm]
      push_cast
      ring_nf

/-- For every smaller nonnegative exponent and every sufficiently small positive
epsilon, the proposed lower bound fails for arbitrarily large denominators. -/
theorem auxiliary {x c ε : ℝ} (hx : Lower (powerMatrix x 2))
    (hc0 : 0 ≤ c) (hc : c < 1) (hε : ε < (1-c)/3) (B : ℝ) :
    ∃ q h p : ℤ, let H := |(q : ℝ)|
      1 < H ∧ B ≤ H ∧ |(h : ℝ)| ≤ H ^ ((2:ℝ)/3) ∧
      out ∅ q * out ∅ p * out ∅ h ^ c * |x * q + x ^ 2 * h - p| < H ^ (1 - ε) := by
  let K := numeratorCost (powerMatrix x 2)
  have hk : 0 < K := cost_pos _
  obtain ⟨T,hT⟩ := absorb (sub_pos.mpr hε) K
  obtain ⟨L,q,p,hL,hM,hB,hML,_,hmain,hh,h23,he⟩ := skew_boxes hx (max T B)
  let M := vecHeight q
  have hm : 0 < M := zero_lt_one.trans hM
  have hq : q ≠ 0 := by
    intro e
    simp [e, vecHeight] at hM
  have hp : out ∅ (p 0) ≤ K * M :=
    numerator_bound hq 0 (he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))
  have hh' : out ∅ (q 1) ^ c ≤ (L : ℝ) ^ c := by
    rw [out_empty]
    exact Real.rpow_le_rpow (by positivity) (max_le hL hh) hc0
  refine ⟨q 0,q 1,p 0,?_⟩
  dsimp
  rw [← hmain]
  refine ⟨hM,(max_le_iff.mp hB).2,hh.trans h23,?_⟩
  have he' : |x * (q 0 : ℝ) + x ^ 2 * (q 1 : ℝ) - (p 0 : ℝ)| ≤ ((L:ℝ) ^ 4)⁻¹ := by
    simpa [error, powerMatrix, Fin.sum_univ_two] using he
  have hq' : out ∅ (q 0) ≤ M := denominator_bound hq _
  calc
    _ ≤ M * (K * M) * (L : ℝ) ^ c * ((L:ℝ) ^ 4)⁻¹ :=
      mul_le_mul (mul_le_mul (mul_le_mul hq' hp (out_empty_pos _).le hm.le) hh'
        (Real.rpow_nonneg (out_empty_pos _).le _) (by positivity)) he' (abs_nonneg _) (by positivity)
    _ ≤ K * M ^ (1-(1-c)/3) := by
      rw [show M * (K * M) = K * M ^ 2 by ring]
      exact skew_product hk hm (zero_lt_one.trans_le hL) hML hc
    _ < M ^ ((1-c)/3-ε) * M ^ (1-(1-c)/3) :=
      mul_lt_mul_of_pos_right (hT _ (max_le_iff.mp hB).1) (by positivity)
    _ = M ^ (1-ε) := by rw [← Real.rpow_add hm]; ring_nf

/-- At tau zero the auxiliary variable can cancel the main variable exactly. -/
theorem endpoint (x B ε : ℝ) :
    ∃ q h p : ℤ, let H := |(q : ℝ)|
      1 < H ∧ B ≤ H ∧ |(h : ℝ)| ≤ H ^ (1-(0:ℝ)) ∧
      out ∅ q * out ∅ h * out ∅ p * |x * q + (-x) * h - p| < H ^ (1-ε) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 B)
  refine ⟨q,q,0,?_⟩
  have h1 := (le_max_left _ _).trans_lt hq
  have hp := zero_lt_one.trans h1
  simpa using And.intro h1 (And.intro ((le_max_right 1 B).trans hq.le)
    (Real.rpow_pos_of_pos hp (1-ε)))

end OrbitProof.Approx
