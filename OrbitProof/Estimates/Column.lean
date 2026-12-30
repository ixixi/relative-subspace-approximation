module

public import OrbitProof.Estimates.Marked
public import OrbitProof.Filtration.Bidegree

/-! # A common denominator for two blocks of monomials -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
variable {Y Z : Type} [Fintype Y] [Fintype Z]

/-- A single denominator works for all the exponents, including the zero
exponent. Each logarithmic cost is incurred at most once per degree. -/
theorem blockDenominator (L : ℕ) {x : Y → K} {q : Y → ℝ}
    (hx : ∀ i, ScalarCost S (x i) (q i)) :
    ∃ n : ℕ, 0 < n ∧ log n ≤ Module.finrank ℚ K * L * (∑ i, q i) ∧
      ∀ a : Y → ℕ, (∑ i, a i) ≤ L → Away S ((n : K) * ∏ i, x i ^ a i) := by
  choose c hc hl hi using fun i => (hx i).denominator
  refine ⟨∏ i, c i ^ L, prod_pos fun i _ => pow_pos (hc i) _, ?_, ?_⟩
  · rw [Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (pow_pos (hc i) L).ne'),
      mul_sum]
    apply sum_le_sum
    intro i _
    rw [Nat.cast_pow, log_pow, mul_right_comm (Module.finrank ℚ K : ℝ)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg L : (0:ℝ) ≤ _)
  · intro a ha
    rw [Nat.cast_prod, ← prod_mul_distrib]
    apply Away.prod
    intro i _
    have h : a i ≤ L :=
      (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ha
    rw [Nat.cast_pow, ← Nat.sub_add_cancel h, pow_add, mul_assoc, ← mul_pow]
    exact ((Away.nat S (c i)).pow _).mul ((hi i).pow _)

theorem blockProduct {L : ℕ} {x : Y → K} {q : Y → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hx : ∀ i, ScalarCost S (x i) (q i)) (hb : ∀ i, q i ≤ Q)
    {a : Y → ℕ} (ha : (∑ i, a i) ≤ L) :
    marked S (∏ i, x i ^ a i) ≤ exp (L * Q) := by
  calc
    _ ≤ ∏ i, (exp Q) ^ a i := by
      rw [map_prod]
      refine prod_le_prod₀ (fun i _ => marked_nonneg _ _) ?_
      intro i _
      rw [map_pow]
      exact pow_le_pow_left₀ (marked_nonneg _ _) ((hx i).product.trans (exp_le_exp.mpr (hb i))) _
    _ = exp ((∑ i, a i : ℕ) * Q) := by rw [exp_nat_mul, prod_pow_eq_pow_sum]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hQ)

theorem blockHeight {L : ℕ} {x : Y → K} {Q : ℝ}
    (hQ : 0 ≤ Q) (hb : ∀ i, height (x i) ≤ Q)
    {a : Y → ℕ} (ha : (∑ i, a i) ≤ L) :
    height (∏ i, x i ^ a i) ≤ L * Q := by
  apply (height_prod_le _ _).trans
  calc
    _ ≤ ∑ i, a i * Q := by
      refine sum_le_sum fun i _ => ?_
      rw [height_pow]
      exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hQ

/-- The coefficient of the leading height cost for one set of variables. -/
def blockFactor (K : Type) [Field K] [NumberField K] (Y : Type) [Fintype Y] : ℝ :=
  (Module.finrank ℚ K : ℝ) * Fintype.card Y + 1

theorem blockFactor_pos (K : Type) [Field K] [NumberField K] (Y : Type) [Fintype Y] :
    0 < blockFactor K Y := by unfold blockFactor; positivity

/-- A bound for the whole block with an explicit denominator term. The
individual costs may vary with the column data. -/
theorem blockCost (L : ℕ) {x : Y → K} {q : Y → ℝ}
    (hx : ∀ i, ScalarCost S (x i) (q i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ Q : ℝ, 0 ≤ Q → (∀ i, q i ≤ Q) →
      log n ≤ Module.finrank ℚ K * (Fintype.card Y : ℝ) * L * Q ∧
      ∀ a : Y → ℕ, (∑ i, a i) ≤ L →
        Away S ((n : K) * ∏ i, x i ^ a i) ∧
        marked S ((n : K) * ∏ i, x i ^ a i) ≤ exp (blockFactor K Y * L * Q) := by
  obtain ⟨n, hn, hl, hi⟩ := blockDenominator L hx
  refine ⟨n, hn, ?_⟩
  intro Q hQ hb
  have hlog : log n ≤ Module.finrank ℚ K * (Fintype.card Y : ℝ) * L * Q := by
    apply hl.trans
    have h := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => hb i))
      (show (0:ℝ) ≤ Module.finrank ℚ K * (L : ℝ) by positivity)
    rw [sum_const, card_univ, nsmul_eq_mul] at h
    exact h.trans_eq (by ring)
  refine ⟨hlog, fun a ha => ⟨hi a ha, ?_⟩⟩
  rw [map_mul]
  apply (mul_le_mul ((marked_le S _).trans (exp_le_exp.mpr ((nat_height_le K hn).trans hlog)))
    (blockProduct hQ hx hb ha) (marked_nonneg _ _) (exp_pos _).le).trans
  rw [← exp_add]
  unfold blockFactor
  exact le_of_eq (congrArg exp (by ring))

/-- A joint denominator. The same integer works for all columns and all
choices of upper bounds on the two sets of costs. -/
theorem jointCost (L P : ℕ) {y : Y → K} {z : Z → K} {q : Y → ℝ} {u : Z → ℝ}
    (hy : ∀ i, ScalarCost S (y i) (q i)) (hz : ∀ j, ScalarCost S (z j) (u j)) :
    ∃ n : ℕ, 0 < n ∧ ∀ Q U : ℝ, 0 ≤ Q → 0 ≤ U → (∀ i, q i ≤ Q) → (∀ j, u j ≤ U) →
      log n ≤ Module.finrank ℚ K * (Fintype.card Y : ℝ) * L * Q +
        Module.finrank ℚ K * (Fintype.card Z : ℝ) * P * U ∧
      ∀ a ∈ exponentBox Y Z L P,
        Away S ((n : K) * biMon y z a) ∧
        marked S ((n : K) * biMon y z a) ≤
          exp (blockFactor K Y * L * Q + blockFactor K Z * P * U) := by
  obtain ⟨c, hc, hc'⟩ := blockCost L hy
  obtain ⟨d, hd, hd'⟩ := blockCost P hz
  refine ⟨c * d, Nat.mul_pos hc hd, ?_⟩
  intro Q U hQ hU hq hu
  obtain ⟨hcl, hca⟩ := hc' Q hQ hq
  obtain ⟨hdl, hda⟩ := hd' U hU hu
  constructor
  · rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    exact add_le_add hcl hdl
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_exponentBox.mp ha
  obtain ⟨hy₁, hy₂⟩ := hca _ ha₁
  obtain ⟨hz₁, hz₂⟩ := hda _ ha₂
  rw [Nat.cast_mul, biMon, mul_mul_mul_comm]
  refine ⟨hy₁.mul hz₁, ?_⟩
  rw [map_mul, exp_add]
  exact mul_le_mul hy₂ hz₂ (marked_nonneg _ _) (exp_pos _).le

end OrbitProof
