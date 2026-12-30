module

public import OrbitProof.Matrix.ProductSpec
public import OrbitProof.Estimates.Outside

/-!
# Nearest integers with a fixed shift

This deduction from R+ is independent of the proof from W alone.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Finset Real

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]
    {e : F →+* ℂ} {X : Matrix I J F}

/-- The shift and prime set are both fixed before the height threshold. -/
def NearestShiftBound (e : F →+* ℂ) (X : Matrix I J F) : Prop :=
  ∀ (b : I → F), (∀ i, (e (b i)).im = 0) →
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (q : J → ℤ), T ≤ vecHeight q →
      vecHeight q ^ (-ε) ≤ (∏ j, out S (q j)) *
        ∏ i, |(∑ j, (e (X i j)).re * (q j : ℝ)) + (e (b i)).re -
          (round ((∑ j, (e (X i j)).re * (q j : ℝ)) + (e (b i)).re) : ℝ)|

theorem shifted_round_out (S : Finset ℕ) (v : J → ℝ) (b : ℝ) (q : J → ℤ)
    (hq : 1 ≤ vecHeight q) :
    out S (round ((∑ j, v j * (q j : ℝ)) + b)) ≤
      (1 + |b| + ∑ j, |v j|) * vecHeight q := by
  let z := (∑ j, v j * (q j : ℝ)) + b
  by_cases hz : round z = 0
  · change out S (round z) ≤ _
    rw [hz, out, ite_eq_left rfl]
    have hs : 0 ≤ ∑ j, |v j| := by positivity
    exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg b]) hq
  refine (out_le S hz).trans ?_
  rw [Int.norm_eq_abs, add_mul]
  have hs : |∑ j, v j * (q j : ℝ)| ≤ (∑ j, |v j|) * vecHeight q := by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have ht := norm_le_vecHeight q j
    rw [Int.norm_eq_abs] at ht
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hb := le_mul_of_one_le_right (by positivity : 0 ≤ 1 + |b|) hq
  have ht := abs_sub_abs_le_abs_sub (round z : ℝ) z
  rw [abs_sub_comm] at ht
  have ha : |z| ≤ |∑ j, v j * (q j : ℝ)| + |b| := abs_add_le _ _
  linarith [abs_sub_round z]

theorem nearestShift (h : ShiftBound e X) : NearestShiftBound e X := by
  intro b hb S hS ε hε
  let c (i : I) := 1 + |(e (b i)).re| + ∑ j, |(e (X i j)).re|
  have hd : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT, hq⟩ := h b hb S hS (ε / 2) hd
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hd).eventually_ge_atTop (∏ i, c i))
  refine ⟨max T U, hT.trans (le_max_left _ _), fun q hmax => ?_⟩
  let H := vecHeight q
  let n : ℝ := Fintype.card I
  let z (i : I) := (∑ j, (e (X i j)).re * (q j : ℝ)) + (e (b i)).re
  let p (i : I) := round (z i)
  have ht := (max_le_iff.mp hmax).1
  have hH : 1 ≤ H := hT.trans ht
  have h0 := zero_lt_one.trans_le hH
  have hp : (∏ i, out S (p i)) ≤ H ^ (n + ε / 2) := by
    calc
      _ ≤ ∏ i, c i * H :=
        prod_le_prod₀ (fun i _ => zero_le_one.trans (out_ge_one _ _))
          (fun i _ => shifted_round_out _ (fun j => (e (X i j)).re) (e (b i)).re q hH)
      _ = (∏ i, c i) * H ^ Fintype.card I := by rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (n + ε / 2) := by
        rw [rpow_add h0, mul_comm, show H ^ n = H ^ Fintype.card I from rpow_natCast _ _]
        exact mul_le_mul_of_nonneg_left (hU H (max_le_iff.mp hmax).2) (pow_nonneg h0.le _)
  let Q := ∏ j, out S (q j)
  let W := ∏ i, |z i - (p i : ℝ)|
  have hQ : 0 ≤ Q := prod_nonneg fun j _ => zero_le_one.trans (out_ge_one _ _)
  have hW : 0 ≤ W := prod_nonneg fun i _ => abs_nonneg _
  change H ^ (-ε) ≤ Q * W
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos h0 (n + ε / 2))
  rw [← rpow_add h0, show -ε + (n + ε / 2) = n - ε / 2 by ring]
  refine (hq q p ht).trans ?_
  change Q * (∏ i, out S (p i)) * W ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg hQ hW)

theorem NearestShiftBound.zero (h : NearestShiftBound e X) : NearestBound e X := by
  simpa [NearestBound] using h 0 (by simp)

end OrbitProof
