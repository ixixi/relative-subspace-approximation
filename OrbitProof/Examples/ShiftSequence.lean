module

public import OrbitProof.Examples.Applications

/-! One fixed shift and a sequence violating the product bound at every large index. -/

@[expose] public noncomputable section

namespace OrbitProof

open Approx Filter

namespace Approx

variable {x : ℝ} {q : ℕ → ℕ} {p : ℕ → ℤ}

/-- The limit and tail estimate apply to the very same sequence of increments. -/
theorem limit_of_steps (hq₀ : 0 < q 0) (hmono : StrictMono q)
    (he : ∀ n, dist (x * q n - p n) (x * q (n+1) - p (n+1)) <
      ((q n : ℝ) ^ (n+1))⁻¹ / 2 / 2 ^ n) :
    ∃ c : ℝ, Tendsto (fun n => x * q n - p n) atTop (nhds c) ∧
      ∀ n, |x * q n - p n - c| ≤ ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n := by
  let f (n : ℕ) := x * q n - p n
  have h1 (n : ℕ) : 1 ≤ (q n : ℝ) := by
    exact_mod_cast (show 1 ≤ q n from hq₀.trans_le (hmono.monotone (Nat.zero_le n)))
  have hdist : ∀ n, dist (f n) (f (n+1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    apply (he n).le.trans
    gcongr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (h1 _))
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  refine ⟨c,hc,?_⟩
  intro n
  let C := ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n
  have ht : Tendsto (fun k => f (k+n)) atTop (nhds c) := hc.comp (tendsto_add_atTop_nat n)
  have hs (k : ℕ) : dist (f (k+n)) (f (k+1+n)) ≤ C / 2 / 2 ^ k := by
    rw [show k + 1 + n = k + n + 1 by omega]
    apply (he (k+n)).le.trans
    rw [pow_add (2:ℝ), ← div_div, div_right_comm _ ((2:ℝ)^k), div_right_comm _ 2]
    have hpos := zero_lt_one.trans_le (h1 n)
    have hb : (q n : ℝ) ≤ q (k+n) := by exact_mod_cast hmono.monotone (Nat.le_add_left n k)
    unfold C
    gcongr
    exact (pow_le_pow_right₀ (h1 n) (show n+1 ≤ k+n+1 by omega)).trans
      (pow_le_pow_left₀ hpos.le hb _)
  have h := dist_le_of_le_geometric_two_of_tendsto₀ hs ht
  rw [zero_add, Real.dist_eq] at h
  exact h

theorem shifted_product_tail {c : ℝ}
    (ht : Tendsto (fun n => (q n : ℝ)) atTop atTop)
    (he : ∀ n, |x * q n - p n - c| ≤ ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n) :
    ∀ᶠ n in atTop, |(p n : ℝ)| ≤ (|x| + |c| + 1) * q n ∧
      out ∅ (q n) * out ∅ (p n) * |x * q n + -c - p n| < 1 := by
  let K := |x| + |-c| + 1
  have hk : 1 ≤ K := by unfold K; simp; positivity
  have hk' := zero_lt_one.trans_le hk
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_gt_atTop K)] with n hn hK
  change K < (q n : ℝ) at hK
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
  refine ⟨?_,?_⟩
  · rw [out_empty] at hp
    simpa only [K, abs_neg] using (le_max_right _ _).trans hp
  rw [out_empty, Int.cast_natCast, Nat.abs_cast, max_eq_right hq.le]
  calc
    _ ≤ q n * (K * (q n : ℝ)) * ((q n : ℝ) ^ 3)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hq'.le) he' (abs_nonneg _) (by positivity)
    _ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity), pow_succ]
      exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hK hq') hq').trans_eq (by ring)

end Approx

/-- In the notation of the paper the index is j = n + 1 and the shift is b = -c. -/
theorem shift_counterexample_sequence {Ω : IntermediateField k ℂ} {x : ℝ} (hΩ : ST Ω)
    (hx : (x : ℂ) ∈ composite Ω) (hx' : (x : ℂ) ∉ orbitField) (q₀ : ℕ) (hq₀ : 2 ≤ q₀) :
    ∃ (q : ℕ → ℕ) (p : ℕ → ℤ) (c : ℝ), q 0 = q₀ ∧ p 0 = 0 ∧ StrictMono q ∧
      Tendsto (fun n => (q n : ℝ)) atTop atTop ∧
      (∀ n, dist (x * q n - p n) (x * q (n+1) - p (n+1)) <
        ((q n : ℝ) ^ (n+1))⁻¹ / 2 / 2 ^ n) ∧
      Tendsto (fun n => x * q n - p n) atTop (nhds c) ∧
      (∀ n, |x * q n - p n - c| ≤ ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n) ∧
      (∀ᶠ n in atTop, |(p n : ℝ)| ≤ (|x| + |c| + 1) * q n ∧
        out ∅ (q n) * out ∅ (p n) * |x * q n + -c - p n| < 1) ∧
      Complex.ofReal (-c) ∉ composite Ω := by
  obtain ⟨q,p,hq,hp,hmono,hs⟩ := increments x q₀ (by omega) 0
  have hlim : Tendsto (fun n => (q n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  obtain ⟨c,hc,he⟩ := limit_of_steps (by omega) hmono hs
  have hprod := shifted_product_tail hlim he
  refine ⟨q,p,c,hq,hp,hmono,hlim,hs,hc,he,hprod,?_⟩
  intro hF
  have h := shift (remainders hΩ hx hx' 1 1)
  obtain ⟨T,_,ht⟩ := h (fun _ => inComposite hF) (fun _ => Complex.ofReal_im (-c)) ∅
    (by simp) 1 zero_lt_one
  obtain ⟨n,hn,_,hbad⟩ := ((hlim.eventually (eventually_ge_atTop T)).and hprod).exists
  have hH : vecHeight (fun _ : Fin 1 => (q n : ℤ)) = (q n : ℝ) := by simp [vecHeight]
  have h' := ht (fun _ => q n) (fun _ => p n) (by rwa [hH])
  have hb' : (algebraMap (composite Ω) ℂ) (inComposite hF) = Complex.ofReal (-c) := rfl
  simp only [Fintype.card_fin, Nat.cast_one, sub_self, Real.rpow_zero, Fin.prod_univ_one,
    Fin.sum_univ_one, Complex.ofReal_re, powerRow, Fin.val_zero, zero_add,
    pow_one, hb', Int.cast_natCast] at h'
  exact hbad.not_ge h'

end OrbitProof
