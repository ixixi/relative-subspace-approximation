module

public import OrbitProof.Estimates.Cost

/-! # Combining the infinite and finite places -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K J : Type} [Field K] [NumberField K] [Fintype J]

/-- A matrix of complex coefficients acts on the embedded vector. -/
def archProduct (σ : K →+* ℂ) (A : Matrix J J ℂ) (x : J → K) : ℝ :=
  ∏ i, ‖A.mulVec (fun j => σ (x j)) i‖

def finiteProduct (S : Marks K) (a : J → K) : ℝ :=
  ∏ p : S.finite, ∏ i, p.val.abv (a i) ^ (Place.fin p.val).weight

theorem finiteProduct_nonneg (S : Marks K) (a : J → K) : 0 ≤ finiteProduct S a :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _

omit [NumberField K] in
theorem archProduct_smul {σ : K →+* ℂ} (A : Matrix J J ℂ) (x : J → K) (c : K) :
    archProduct σ A (c • x) = ‖σ c‖ ^ Fintype.card J * archProduct σ A x := by
  have e : (fun j => σ ((c • x) j)) = σ c • (fun j => σ (x j)) := by
    funext j
    simp
  rw [archProduct, e, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, prod_mul_distrib, prod_const,
    card_univ, archProduct]

/-- Split the two types of places before making any estimate. -/
theorem rawProduct_split (S : Marks K) (σ : InfinitePlace K → K →+* ℂ)
    (A : InfinitePlace K → Matrix J J ℂ) (x : J → K) :
    rawProduct (localValues S σ A) x =
      (∏ v : InfinitePlace K, (archProduct (σ v) (A v) x) ^ (Place.inf v).weight) *
      finiteProduct S x := by
  rw [rawProduct, S.prod]
  refine congrArg₂ (· * ·) (Fintype.prod_congr _ _ ?_) rfl
  intro v
  exact (Real.finsetProd_rpow _ _ (fun i _ => norm_nonneg ((A v).mulVec (fun j => σ v (x j)) i)) _)

theorem finiteProduct_mul (S : Marks K) (a u : J → K) :
    finiteProduct S (a * u) = finiteProduct S a * finiteProduct S u := by
  simp only [finiteProduct, Pi.mul_apply, map_mul, Real.mul_rpow (AbsoluteValue.nonneg _ _)
    (AbsoluteValue.nonneg _ _), prod_mul_distrib]

theorem marked_columns (S : Marks K) (x : J → K) :
    (∏ j, marked S (x j)) =
      (∏ v : InfinitePlace K, (∏ j, v.val (x j)) ^ (Place.inf v).weight) *
      finiteProduct S x := by
  change (∏ j, ∏ v : S, v.val.abv (x j) ^ v.val.weight) = _
  rw [Finset.prod_comm, S.prod]
  refine congrArg₂ (· * ·) (Fintype.prod_congr _ _ ?_) rfl
  intro v
  exact (Real.finsetProd_rpow _ _ (fun i _ => v.val.nonneg (x i)) _)

/-- Bound the product after insertion of the denominator. Each real or
complex place is free to use a different matrix, with the same saving. -/
theorem rawProduct_bound (S : Marks K) (σ : InfinitePlace K → K →+* ℂ)
    (hσ : ∀ v x, ‖σ v x‖ = v.val x)
    (A : InfinitePlace K → Matrix J J ℂ) (a u : J → K) (c : K)
    {b e g : ℝ} (harch : ∀ v, archProduct (σ v) (A v) (a * u) ≤
      exp b * ∏ j, v.val (u j))
    (hfin : finiteProduct S a ≤ exp e)
    (hcost : ∀ j, marked S (c * u j) ≤ exp g) :
    rawProduct (localValues S σ A) (c • (a * u)) ≤ exp (b + e + Fintype.card J * g) := by
  have harch' (v : InfinitePlace K) :
      archProduct (σ v) (A v) (c • (a * u)) ^ (Place.inf v).weight ≤
        exp (b * (Place.inf v).weight) *
          (∏ j, v.val ((c • u) j)) ^ (Place.inf v).weight := by
    rw [exp_mul, ← Real.mul_rpow (exp_pos _).le (prod_nonneg fun _ _ => v.val.nonneg _)]
    apply Real.rpow_le_rpow (prod_nonneg fun _ _ => norm_nonneg _) _ (Place.weight_pos _).le
    change archProduct (σ v) (A v) (c • (a * u)) ≤ _
    rw [archProduct_smul, hσ]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, prod_mul_distrib, prod_const, card_univ]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (harch v) (pow_nonneg (v.val.nonneg _) _)
  have he := prod_le_prod₀ (s := univ)
    (fun _ _ => Real.rpow_nonneg (prod_nonneg fun _ _ => norm_nonneg _) _)
    (fun v _ => harch' v)
  rw [prod_mul_distrib, ← exp_sum, ← mul_sum, Place.sum_weight_inf, mul_one] at he
  have hcost' : (∏ j, marked S ((c • u) j)) ≤ exp (Fintype.card J * g) := by
    rw [exp_nat_mul, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => marked_nonneg _ _) (fun j _ => hcost j)
  rw [marked_columns] at hcost'
  have hc : c • (a * u) = a * (c • u) := by
    funext i
    exact mul_left_comm _ _ _
  rw [rawProduct_split, exp_add, exp_add]
  apply (mul_le_mul_of_nonneg_right he (finiteProduct_nonneg _ _)).trans
  rw [hc, finiteProduct_mul, mul_mul_mul_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfin (exp_pos _).le) hcost'
    (mul_nonneg (prod_nonneg fun _ _ => Real.rpow_nonneg
      (prod_nonneg fun _ _ => AbsoluteValue.nonneg _ _) _) (finiteProduct_nonneg _ _))
    (mul_nonneg (exp_pos _).le (exp_pos _).le)

end OrbitProof
