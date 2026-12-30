module

public import OrbitProof.Examples.ShiftLimit
public import OrbitProof.Examples.Height

/-! A single real shift defeating every threshold in one dimension. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

theorem shifted_numerator {x b : ℝ} {q p : ℤ} (hq : 1 ≤ (q : ℝ))
    (he : |x * q + b - p| ≤ 1) :
    out ∅ p ≤ (|x| + |b| + 1) * (q : ℝ) := by
  rw [out_empty]
  have hq' := zero_le_one.trans hq
  refine max_le (one_le_mul_of_one_le_of_one_le (by simp; positivity) hq) ?_
  calc
    _ = |x * q + b - (x * q + b - p)| := by ring_nf
    _ ≤ |x * q + b| + |x * q + b - p| := abs_sub ..
    _ ≤ |x * q| + |b| + 1 := add_le_add (abs_add_le _ _) he
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hq', add_mul, add_mul, one_mul]
      exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) hq)) hq

def BadShift (x b : ℝ) : Prop :=
  ∀ B : ℝ, ∃ q p : ℤ, 1 < (q : ℝ) ∧ B ≤ (q : ℝ) ∧
    out ∅ q * out ∅ p * |x * q + b - p| < 1

theorem bad_shift (x : ℝ) : ∃ b, BadShift x b := by
  obtain ⟨q,p,c,_,_,hmono,_,he⟩ := shift_limit x 2 (by decide) 0
  refine ⟨-c,?_⟩
  intro B
  let K := |x| + |-c| + 1
  have hk : 1 ≤ K := by unfold K; simp; positivity
  have hk' := zero_lt_one.trans_le hk
  have ht : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  obtain ⟨n,hn,hB⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_gt_atTop (max K B)))).exists
  have hK : K < (q n : ℝ) := (le_max_left _ _).trans_lt hB
  have hq := hk.trans_lt hK
  have hq' := zero_lt_one.trans hq
  have he' : |x * (q n : ℝ) + -c - p n| ≤ ((q n : ℝ) ^ 3)⁻¹ := by
    rw [show x * (q n : ℝ) + -c - p n = x * q n - p n - c by ring]
    apply (he n).trans
    apply (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le (by omega))
  have hp : out ∅ (p n) ≤ K * (q n : ℝ) :=
    shifted_numerator (q := q n) (x := x) (b := -c) (by simpa using hq.le)
      (by simpa using he'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)))
      |>.trans_eq (by simp [K])
  refine ⟨q n,p n,by simpa using hq,by simpa using (le_max_right K B).trans hB.le,?_⟩
  rw [out_empty, Int.cast_natCast, Nat.abs_cast, max_eq_right hq.le]
  calc
    _ ≤ q n * (K * (q n : ℝ)) * ((q n : ℝ) ^ 3)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hq'.le) he' (abs_nonneg _) (by positivity)
    _ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity), pow_succ]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hK hq') hq').trans_eq (by ring)

end OrbitProof.Approx
