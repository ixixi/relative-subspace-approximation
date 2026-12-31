module

public import OrbitProof.Simultaneous.Lower

/-! Uniform saturation of all the weighted bounds. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Finset

variable {I D : Type} [Fintype I] [Fintype D]

def weights (a : D → ℝ) (w : I → ℝ) : D ⊕ I ⊕ I → ℝ :=
  Sum.elim a (Sum.elim (fun _ => 0) (fun i => -w i))

theorem weights_sum {a : D → ℝ} {w : I → ℝ} (hs : ∑ j, a j = ∑ i, w i) :
    ∑ j, weights a w j = 0 := by
  simp [weights, Fintype.sum_sum_type, hs]

theorem out_cap (S : Finset ℕ) {z : ℤ} {x : ℝ} (hx : 1 ≤ x) (hz : |(z : ℝ)| ≤ x) :
    out S z ≤ x := by
  by_cases h : z = 0
  · simpa [out, h] using hx
  · exact (out_le S h).trans (by rwa [Int.norm_eq_abs])

def cost (A : Matrix I D ℝ) : ℝ := 2 + ∑ i, ∑ j, |A i j|

theorem cost_two (A : Matrix I D ℝ) : 2 ≤ cost A := by
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

theorem numerator_cap (A : Matrix I D ℝ) (S : Finset ℕ)
    {u : D → ℤ} {p : I → ℤ} (hu : u ≠ 0) (i : I) (he : |residual A u p i| ≤ 2) :
    out S (p i) / vecHeight u ≤ cost A := by
  have hU := height_one hu
  have hp := zero_lt_one.trans_le hU
  rw [div_le_iff₀ hp]
  apply out_cap S (one_le_mul_of_one_le_of_one_le (by linarith [cost_two A]) hU)
  have e : (p i : ℝ) = ∑ j, A i j * (u j : ℝ) - residual A u p i := by
    unfold residual
    ring
  rw [e, cost, add_mul, add_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ (he.trans (by linarith)))
  have hi : ∑ j, |A i j| ≤ ∑ k, ∑ j, |A k j| :=
    single_le_sum (f := fun k => ∑ j, |A k j|) (by intros; positivity) (mem_univ _)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hi hp.le))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul, ← Int.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_vecHeight u j) (abs_nonneg _)

theorem caps {A : Matrix I D ℝ} {a : D → ℝ} {w : I → ℝ} {t : ℝ}
    {u : D → ℤ} {p : I → ℤ} (hu : InBox A a w t u p)
    (ha : ∀ j, 0 ≤ a j) (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t)
    (S : Finset ℕ) (j : D ⊕ I ⊕ I) :
    factors A S u p j ≤ exp (log (cost A) + weights a w j * t) := by
  have hc : 1 ≤ cost A := by linarith [cost_two A]
  rw [exp_add, exp_log (zero_lt_one.trans_le hc)]
  rcases j with j | i | i
  · exact (out_cap _ (one_le_exp_iff.mpr (mul_nonneg (ha j) ht)) (hu.2.1 j)).trans
      (le_mul_of_one_le_left (exp_pos _).le hc)
  · simp only [factors, weights, Sum.elim_inl, Sum.elim_inr, zero_mul, exp_zero, mul_one]
    apply numerator_cap A S hu.1
    refine (hu.2.2 i).trans (mul_le_of_le_one_right (by norm_num) ?_)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hw i) ht))
  · simp only [factors, weights, Sum.elim_inr, neg_mul]
    exact (hu.2.2 i).trans (mul_le_mul_of_nonneg_right (cost_two A) (exp_pos _).le)

/-- The sum of the nonnegative logarithmic shortfalls controls each one. -/
theorem saturation {J : Type} [Fintype J] {f w : J → ℝ} {b t L : ℝ}
    (hf : ∀ j, 0 ≤ f j) (hs : ∑ j, w j = 0) (hb : 0 ≤ b)
    (hl : exp (-L) ≤ ∏ j, f j) (hu : ∀ j, f j ≤ exp (b + w j * t)) (i : J) :
    0 < f i ∧ |log (f i) - w i * t| ≤ |L| + Fintype.card J * b := by
  classical
  have hp : ∀ j, 0 < f j := by
    intro j
    apply lt_of_le_of_ne (hf j)
    intro h
    exact (exp_pos _).not_ge (hl.trans_eq (prod_eq_zero (mem_univ j) h.symm))
  have hh := log_le_log (exp_pos _) hl
  rw [log_exp, log_prod (fun j _ => (hp j).ne')] at hh
  let d j := b + w j * t - log (f j)
  have hd (j) : 0 ≤ d j := sub_nonneg.mpr ((log_le_iff_le_exp (hp j)).mpr (hu j))
  have hi := single_le_sum (f := d) (fun j _ => hd j) (mem_univ i)
  have hi' := hd i
  simp only [d, sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, zero_mul, add_zero,
    sum_const, card_univ, nsmul_eq_mul] at hi hi'
  have hn : (1 : ℝ) ≤ Fintype.card J := by
    let _ := Nonempty.intro i
    exact_mod_cast Fintype.card_pos (α := J)
  have hcard := mul_le_mul_of_nonneg_right hn hb
  refine ⟨hp i, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [le_abs_self L]
  · linarith [abs_nonneg L]

/-- The threshold depends on the prime set and the desired accuracy but
is uniform over all the weights and over all differences in the box. -/
theorem uniform {A : Matrix I D ℝ} (h : Lower A) {S : Finset ℕ}
    (hS : ∀ r ∈ S, Nat.Prime r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (t : ℝ) (a : D → ℝ) (w : I → ℝ) (u : D → ℤ) (p : I → ℤ),
      T ≤ t → (∀ j, 0 ≤ a j ∧ a j ≤ 1) → (∀ i, 0 ≤ w i) →
      (∑ j, a j = ∑ i, w i) → InBox A a w t u p →
      ∀ j, 0 < factors A S u p j ∧
        |log (factors A S u p j) / t - weights a w j| ≤ δ := by
  obtain ⟨C, hC⟩ := lower_all h hS (half_pos hδ)
  let K := (Fintype.card (D ⊕ I ⊕ I) : ℝ) * log (cost A)
  refine ⟨max 1 ((|C| + K) / (δ / 2)), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro t a w u p ht ha hw hs hu j
  have ht0 := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have hk := (div_le_iff₀ (half_pos hδ)).mp ((le_max_right _ _).trans ht)
  have hU : vecHeight u ≤ exp t := by
    apply Products.height_le (exp_pos _).le
    intro i
    exact (hu.2.1 i).trans (exp_le_exp.mpr (mul_le_of_le_one_left ht0.le (ha i).2))
  have hl : exp (-(δ / 2 * t + C)) ≤ ∏ j, factors A S u p j := by
    convert hC u p t hu.1 hU using 2
    ring
  obtain ⟨hp, hb⟩ := saturation (factors_nonneg A S u p) (weights_sum hs)
    (log_nonneg (show 1 ≤ cost A by linarith [cost_two A])) hl
    (caps hu (fun i => (ha i).1) hw ht0.le S) j
  refine ⟨hp, ?_⟩
  rw [div_sub' ht0.ne', abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
  rw [mul_comm t]
  refine hb.trans ?_
  have hh := abs_add_le (δ / 2 * t) C
  rw [abs_of_pos (mul_pos (half_pos hδ) ht0)] at hh
  change |δ / 2 * t + C| + K ≤ δ * t
  linarith

end OrbitProof.Simultaneous
