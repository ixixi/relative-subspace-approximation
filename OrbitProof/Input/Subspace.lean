module

public import OrbitProof.Orbit.Basic
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.IntegerHeight
public import OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# The projective input and its unnormalized form

A single vector is used at all the places. Only its entries are carried
through the archimedean embeddings. No logarithm of a linear form is taken.
-/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d : Type} [Fintype d]

/-- The absolute values of the local forms, coordinate forms at finite places. -/
def localValues (S : Marks K) (σ : InfinitePlace K → K →+* ℂ)
    (A : InfinitePlace K → Matrix d d ℂ) : S → (d → K) → d → ℝ :=
  S.elim (fun v x i => ‖(A v).mulVec (fun j => σ v (x j)) i‖)
    (fun p x i => p.val.abv (x i))

/-- Projective subspace theorem with coordinate forms at the finite places. -/
def ST (Ω : IntermediateField k ℂ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Marks K) (d : Type) [Fintype d],
    2 ≤ Fintype.card d →
    ∀ (σ : InfinitePlace K → K →+* ℂ), (∀ v x, ‖σ v x‖ = v.val x) →
    ∀ A : InfinitePlace K → Matrix d d ℂ,
    (∀ v, LinearIndependent ℂ (A v).row) → (∀ v i j, A v i j ∈ Ω) →
    ProductConclusion S (localValues S σ A)

attribute [local instance] Arith.primes_fact

/-- Specialize the stronger input that permits algebraic forms at finite places. -/
theorem st_of_generalProjective {Ω : IntermediateField k ℂ}
    (h : GeneralProjective (Ω.restrictScalars ℚ)) : ST Ω := by
  intro K _ _ S d _ hd σ hσ A ha hA
  let τ : ∀ p : S.finite, K →+* closureAt (S.fin p).val.base :=
    fun p => PPlace.embedding (K := K) (p := p.val.resPrime.val) ⟨p.val, rfl⟩
  have hτ (p : S.finite) (x : K) : ‖τ p x‖ = (S.fin p).val.abv x :=
    PPlace.norm_embedding (K := K) (p := p.val.resPrime.val) ⟨p.val, rfl⟩ x
  let emb : ∀ v : S, K →+* closureAt v.val.base := S.elim σ τ
  let L : ∀ v : S, Matrix d d (closureAt v.val.base) :=
    S.elim A (fun _ => 1)
  have he : ∀ v x, ‖emb v x‖ = v.val.abv x := S.elim hσ hτ
  have hl : ∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row :=
    S.elim ha (fun _ => Matrix.linearIndependent_rows_of_isUnit isUnit_one)
  have hc : ∀ (v : S) i j, L v i j ∈ coeffFieldAt (Ω.restrictScalars ℚ) v.val.base := by
    refine S.elim (fun v i j => hA v i j) ?_
    intro p i j
    change (1 : Matrix d d (closureAt (S.fin p).val.base)) i j ∈ _
    rw [Matrix.one_apply]
    split
    · exact one_mem _
    · exact zero_mem _
  have eq : localValues S σ A =
      (fun v x i => ‖(L v).mulVec (fun j => emb v (x j)) i‖) := by
    funext v x i
    rcases v with ⟨v | p, hp⟩
    · rfl
    · change p.abv (x i) =
        ‖(1 : Matrix d d _).mulVec (fun j => τ ⟨p, hp⟩ (x j)) i‖
      rw [Matrix.one_mulVec, hτ]
      rfl
  rw [eq]
  exact h K S d hd emb he L hl hc

/-- The product before any division by local vector norms. -/
def rawProduct {S : Marks K} (m : S → (d → K) → d → ℝ) (x : d → K) :=
  ∏ v : S, ∏ i, m v x i ^ v.val.weight

/-- Integrality away from the marked places, including at zero. -/
def IntegralOutside (S : Marks K) (x : d → K) : Prop :=
  ∀ v ∉ S, ∀ i, v.abv (x i) ≤ 1

theorem IntegralOutside.height_le {S : Marks K} {x : d → K} (h : IntegralOutside S x) :
    projHt x ≤ ∑ v : S, v.val.weight * log (supNormAt v.val x) := by
  apply S.finsum_le_sum ((hasFiniteSupport_log_supNormAt x).mul_right Place.weight)
  intro v hv
  exact mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le <|
    log_nonpos (supNormAt_nonneg _ _) (v.abvMax_le zero_le_one (h v hv))

theorem normalizedProduct_eq {S : Marks K} {m : S → (d → K) → d → ℝ}
    {x : d → K} (hx : x ≠ 0) (hm : ∀ v i, 0 ≤ m v x i) :
    normalizedProduct m x = rawProduct m x /
      exp (Fintype.card d * ∑ v : S, v.val.weight * log (supNormAt v.val x)) := by
  have h (v : S) (i : d) :
      (m v x i / supNormAt v.val x) ^ v.val.weight =
        m v x i ^ v.val.weight / exp (v.val.weight * log (supNormAt v.val x)) := by
    rw [Real.div_rpow (hm v i) (supNormAt_nonneg _ _),
      Real.rpow_def_of_pos (supNormAt_pos _ hx), mul_comm]
  simp_rw [normalizedProduct, h, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Finset.prod_pow, rawProduct, Real.exp_nat_mul, Real.exp_sum]

theorem normalizedProduct_lt {S : Marks K} {m : S → (d → K) → d → ℝ}
    {x : d → K} (hx : x ≠ 0) (hm : ∀ v i, 0 ≤ m v x i)
    (hi : IntegralOutside S x) {C N κ : ℝ} (hC : 0 ≤ C) (hN : 0 < N) (hκ : 0 < κ)
    (hh : projHt x ≤ C * N) (hr : rawProduct m x ≤ exp (-κ * N)) :
    normalizedProduct m x <
      exp (-(Fintype.card d + κ / (1 + C)) * projHt x) := by
  rw [normalizedProduct_eq hx hm, div_lt_iff₀ (exp_pos _), ← exp_add]
  apply hr.trans_lt
  rw [exp_lt_exp]
  have h : κ / (1 + C) * projHt x < κ * N := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh hκ.le]
  have hl := mul_le_mul_of_nonneg_left hi.height_le (Nat.cast_nonneg (Fintype.card d) : (0:ℝ) ≤ _)
  linarith

theorem localValues_nonneg (S : Marks K) (σ : InfinitePlace K → K →+* ℂ)
    (A : InfinitePlace K → Matrix d d ℂ) (x : d → K) (v : S) (i : d) :
    0 ≤ localValues S σ A v x i := by
  rcases v with ⟨w | p, _⟩
  · exact norm_nonneg _
  · exact p.abv.nonneg _

theorem markedProduct_ge_one {S : Marks K} {x : K} (hx : x ≠ 0)
    (hi : ∀ v ∉ S, v.abv x ≤ 1) :
    1 ≤ ∏ v : S, v.val.abv x ^ v.val.weight := by
  have he : (0 : ℝ) ≤ ∑ v : S, v.val.weight * log (v.val.abv x) := by
    rw [← Place.product_formula x]
    exact S.finsum_le_sum ((Place.hasFiniteSupport_log x).mul_right Place.weight)
      (fun v hv => mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le
        (log_nonpos (v.abv.nonneg x) (hi v hv)))
  apply (show (1 : ℝ) ≤ exp (∑ v : S, v.val.weight * log (v.val.abv x)) by
    simpa only [exp_zero] using exp_le_exp.mpr he).trans
  rw [exp_sum]
  apply le_of_eq
  exact Fintype.prod_congr _ _ fun v => by
    rw [Real.rpow_def_of_pos (v.val.abv.pos hx), mul_comm]

/-- In dimension one the marked product is bounded below by a fixed
positive constant, even if the projective height vanishes. -/
theorem rawProduct_one_lower (S : Marks K) [Unique d]
    (σ : InfinitePlace K → K →+* ℂ) (hσ : ∀ v x, ‖σ v x‖ = v.val x)
    (A : InfinitePlace K → Matrix d d ℂ) (ha : ∀ v, LinearIndependent ℂ (A v).row) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : d → K, x ≠ 0 → IntegralOutside S x →
      c ≤ rawProduct (localValues S σ A) x := by
  let a : S → ℝ := S.elim (fun v => ‖A v default default‖) (fun _ => 1)
  have apos (v : S) : 0 < a v := by
    rcases v with ⟨w|p, _⟩
    · refine norm_pos_iff.mpr (show A w default default ≠ 0 from ?_)
      intro h
      refine (ha w).ne_zero default ?_
      funext i
      rw [Subsingleton.elim i default]
      exact h
    · exact one_pos
  refine ⟨∏ v : S, a v ^ v.val.weight,
    Finset.prod_pos fun v _ => Real.rpow_pos_of_pos (apos v) _, ?_⟩
  intro x hx hi
  have hx' : x default ≠ 0 := by
    intro h
    apply hx
    funext i
    rw [Subsingleton.elim i default]
    exact h
  have he (v : S) : localValues S σ A v x default = a v * v.val.abv (x default) := by
    rcases v with ⟨w | p, _⟩
    · change ‖(A w).mulVec _ default‖ = ‖A w default default‖ * w.val (x default)
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_unique, Matrix.row_apply, norm_mul, hσ]
    · exact (one_mul _).symm
  have hb := markedProduct_ge_one (S := S) hx' (fun v hv => hi v hv default)
  simp_rw [rawProduct, Fintype.prod_unique, he,
    Real.mul_rpow (apos _).le (AbsoluteValue.nonneg _ _), Finset.prod_mul_distrib]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun v _ =>
    (Real.rpow_pos_of_pos (apos v) _).le) hb

/-- An exponentially small raw product produces one nonzero linear form
annihilating infinitely many vectors. All constants may depend on the fixed
system. The factor multiplying the height bound need not be strictly positive. -/
theorem rawCover {Ω : IntermediateField k ℂ} (hΩ : ST Ω) (S : Marks K)
    (σ : InfinitePlace K → K →+* ℂ) (hσ : ∀ v x, ‖σ v x‖ = v.val x)
    (A : InfinitePlace K → Matrix d d ℂ)
    (ha : ∀ v, LinearIndependent ℂ (A v).row) (hA : ∀ v i j, A v i j ∈ Ω)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) (x : ℕ → d → K)
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hx : ∀ᶠ n in atTop, x n ≠ 0)
    (hi : ∀ᶠ n in atTop, IntegralOutside S (x n))
    (hh : ∀ᶠ n in atTop, projHt (x n) ≤ C * N n)
    (hr : ∀ᶠ n in atTop, rawProduct (localValues S σ A) (x n) ≤ exp (-κ * N n)) :
    ∃ f : (d → K) →ₗ[K] K, f ≠ 0 ∧ ∃ᶠ n in atTop, f (x n) = 0 := by
  by_cases hd : 2 ≤ Fintype.card d
  · obtain ⟨U, hu, hc⟩ := hΩ K S d hd σ hσ A ha hA (κ / (1 + C)) (by positivity)
    have h : ∀ᶠ n in atTop, ∃ W : U, x n ∈ W.val := by
      filter_upwards [hx, hi, hh, hr, hN.eventually (eventually_gt_atTop 0)]
        with n hn hi' hh' hr' hN'
      obtain ⟨W, hW, hm⟩ := hc (x n) hn
        (normalizedProduct_lt hn (localValues_nonneg S σ A (x n)) hi' hC hN' hκ hh' hr')
      exact ⟨⟨W, hW⟩, hm⟩
    obtain ⟨W, hW⟩ := frequently_exists.mp h.frequently
    obtain ⟨f, hf, hker⟩ := W.val.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hu _ W.prop))
    exact ⟨f, hf, hW.mono fun _ hw => hker hw⟩
  obtain ⟨n, hn⟩ := hx.exists
  have : Nonempty d := (Function.ne_iff.mp hn).nonempty
  have hcard := Fintype.card_pos (α := d)
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (show Fintype.card d = 1 by omega)
  obtain ⟨c, hc, hlow⟩ := rawProduct_one_lower S σ hσ A ha
  have he := (hN.const_mul_atTop hκ).eventually (eventually_gt_atTop (-log c))
  obtain ⟨j, hj, hj', hj'', hj'''⟩ := (hx.and (hi.and (hr.and he))).exists
  have he' := (hlow (x j) hj hj').trans hj''
  exact False.elim (by linarith [(log_le_iff_le_exp hc).mpr he'])

end OrbitProof
