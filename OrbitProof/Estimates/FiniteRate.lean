module

public import OrbitProof.Estimates.Finite
public import OrbitProof.Estimates.Rate

/-! # Finite savings from a full block over each marked coordinate -/

public section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]
    {J R U D I F : Type} [Fintype J] [Fintype R] [Fintype U] [Fintype D] [Field F]
    {e : F →+* ℂ} {S : Finset ℕ} {a : ℕ → D → ℤ} {a₀ : D → ℝ}
    {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ}

theorem finiteProduct_block {s : Marks K} (hs : (abovePrimes K S).finite ⊆ s.finite)
    (hp : ∀ p ∈ S, p.Prime) (x : J → ℤ) (i : R ↪ J) :
    finiteProduct s (fun j => (x j : K)) ≤
      exp (∑ r, (log (out S (x (i r))) - log ‖x (i r)‖)) := by
  have hprod : finiteProduct s (fun j => (x j : K)) = ∏ j, finiteWeight s (x j : K) := by
    rw [finiteProduct, Finset.prod_comm]
    exact prod_congr rfl fun j _ =>
      prod_attach s.finite (fun v => v.abv (x j : K) ^ (Place.fin v).weight)
  rw [hprod, ← prod_sdiff (subset_univ (univ.map i)), prod_map, exp_sum]
  refine (mul_le_of_le_one_left
    (prod_nonneg fun _ _ => finiteWeight_nonneg _ _)
    (prod_le_one₀ (fun _ _ => finiteWeight_nonneg _ _)
      (fun _ _ => finiteWeight_int_le_one _ _))).trans ?_
  apply prod_le_prod₀ (fun _ _ => finiteWeight_nonneg _ _)
  intro r _
  by_cases hz : x (i r) = 0
  · simpa [hz, out] using finiteWeight_int_le_one s 0
  refine (finiteWeight_mono hs (x (i r))).trans ?_
  rw [finiteWeight_eq K hp hz, exp_sub, exp_log (zero_lt_one.trans_le (out_ge_one _ _)),
    exp_log (norm_pos_iff.mpr hz)]

theorem WeightData.finiteRate (h : WeightData e S a a₀ L w t β)
    {s : Marks K} (hs : (abovePrimes K S).finite ⊆ s.finite)
    (r : J → D) (B : R ↪ D) (i : (R × U) ↪ J) (hi : ∀ v, r (i v) = B v.1)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
    finiteProduct s (fun j => (a n (r j) : K)) ≤
      exp ((-(Fintype.card U : ℝ) * ∑ b, (t (B b) - β (B b)) + ε) * scaleNat (a n)) := by
  have hlim : Tendsto
      (fun n => (∑ v : R × U, (log (out S (a n (B v.1))) - log ‖a n (B v.1)‖)) /
        scaleNat (a n)) atTop (𝓝 (-(Fintype.card U : ℝ) * ∑ b, (t (B b) - β (B b)))) := by
    have hh (v : R × U) := (h.rescale (x := fun n => log (out S (a n (B v.1))))
      (h.outside _)).sub (h.rescale (x := fun n => log ‖a n (B v.1)‖) (h.size _))
    have ht := tendsto_finsetSum univ (fun v _ => hh v)
    simp only [← sub_div, ← sum_div] at ht
    have hc : (∑ v : R × U, (β (B v.1) - t (B v.1))) =
        -(Fintype.card U : ℝ) * ∑ b, (t (B b) - β (B b)) := by
      rw [Fintype.sum_prod_type, mul_sum]
      exact sum_congr rfl fun b _ => by dsimp; rw [sum_const, card_univ, nsmul_eq_mul]; ring
    rw [hc] at ht
    exact ht
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    h.scale.eventually (eventually_gt_atTop 0)] with n hn hN
  refine (finiteProduct_block hs h.primes (a n ∘ r) i).trans (exp_le_exp.mpr ?_)
  simpa only [Function.comp_apply, hi] using ((div_lt_iff₀ hN).mp hn).le

end OrbitProof
