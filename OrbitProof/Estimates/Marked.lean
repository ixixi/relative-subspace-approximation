module

public import OrbitProof.Input.Height
public import OrbitProof.Input.Subspace

/-! # The cost of one factor at the marked places -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def marked (S : Marks K) : K →* ℝ where
  toFun x := ∏ v : S, v.val.abv x ^ v.val.weight
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Real.mul_rpow (AbsoluteValue.nonneg _ _) (AbsoluteValue.nonneg _ _),
      Finset.prod_mul_distrib]

theorem marked_nonneg (S : Marks K) (x : K) : 0 ≤ marked S x :=
  prod_nonneg fun _ _ => Real.rpow_nonneg (AbsoluteValue.nonneg _ _) _

theorem marked_le (S : Marks K) (x : K) : marked S x ≤ exp (height x) := by
  let a : Fin 2 → K := ![x, 1]
  have h1 (v : Place K) : 1 ≤ supNormAt v a := by
    simpa [a] using le_supNormAt v a 1
  have h2 (v : Place K) : v.abv x ≤ supNormAt v a := le_supNormAt v a 0
  have h3 : (∑ v : S, v.val.weight * log (supNormAt v.val a)) ≤ projHt a := by
    have h := S.finsum_le_sum
      (((hasFiniteSupport_log_supNormAt a).mul_right Place.weight).neg)
      (fun v _ => neg_nonpos.mpr (mul_nonneg v.weight_pos.le (log_nonneg (h1 v))))
    simpa only [Pi.neg_apply, Pi.mul_apply, finsum_neg_distrib, sum_neg_distrib, neg_le_neg_iff,
      projHt] using h
  have hh : height x = projHt a := by
    rw [height_eq, Height.logHeight₁_eq_logHeight, projHt_eq_height]
  rw [hh]
  apply le_trans _ (exp_le_exp.mpr h3)
  rw [exp_sum]
  refine Finset.prod_le_prod₀ (fun v _ => Real.rpow_nonneg (v.val.abv.nonneg _) _) ?_
  intro v _
  rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (h1 _))]
  exact Real.rpow_le_rpow (v.val.abv.nonneg _) (h2 _) v.val.weight_pos.le

theorem marked_eq_one (S : Marks K) {x : K} (hx : x ≠ 0)
    (hu : ∀ v ∉ S, v.abv x = 1) : marked S x = 1 := by
  have h1 : 1 ≤ marked S x := markedProduct_ge_one hx (fun v hv => (hu v hv).le)
  have h2 : 1 ≤ marked S x⁻¹ :=
    markedProduct_ge_one (inv_ne_zero hx) fun v hv => by rw [map_inv₀, hu v hv, inv_one]
  refine le_antisymm ?_ h1
  calc
    marked S x ≤ marked S x * marked S x⁻¹ :=
      le_mul_of_one_le_right (marked_nonneg _ _) h2
    _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]

/-- The local integrality test for a single scalar. -/
def Away (S : Marks K) (x : K) : Prop := ∀ v ∉ S, v.abv x ≤ 1

theorem Away.of_integral (S : Marks K) {x : K} (hx : IsIntegral ℤ x) : Away S x := by
  rintro (v|v) hv
  · exact False.elim (hv (S.mem_inf v))
  · exact (FinPlace.isIntegral_iff x).mp hx v

theorem Away.nat (S : Marks K) (m : ℕ) : Away S (m : K) :=
  .of_integral S (isIntegral_natCast m : IsIntegral ℤ (m : K))

theorem Away.int (S : Marks K) (m : ℤ) : Away S (m : K) :=
  .of_integral S (isIntegral_intCast m : IsIntegral ℤ (m : K))

theorem Away.mul {S : Marks K} {x y : K} (hx : Away S x) (hy : Away S y) : Away S (x * y) := by
  intro v hv
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.abv.nonneg _) (hy v hv)).trans (hx v hv)

theorem Away.pow {S : Marks K} {x : K} (hx : Away S x) (n : ℕ) : Away S (x ^ n) := by
  intro v hv
  rw [map_pow]
  exact pow_le_one₀ (v.abv.nonneg _) (hx v hv)

theorem Away.prod {S : Marks K} {ι : Type} (s : Finset ι) {x : ι → K}
    (hx : ∀ i ∈ s, Away S (x i)) : Away S (∏ i ∈ s, x i) := by
  intro v hv
  rw [map_prod]
  exact prod_le_one₀ (fun i _ => v.abv.nonneg _) (fun i hi => hx i hi v hv)

theorem nat_height_le (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : 0 < m) :
    height (m : K) ≤ log m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine affineHeight_le_of_integral (x := fun _ : Unit => (m : K))
    (log_nonneg h) (fun _ => isIntegral_natCast m) ?_
  intro σ _
  rw [map_natCast, Complex.norm_natCast, exp_log (zero_lt_one.trans_le h)]

/-- The scalar cost bounds the marked product and supplies an integer
denominator. In the unit case it is zero regardless of the height. -/
structure ScalarCost (S : Marks K) (x : K) (q : ℝ) : Prop where
  nonneg : 0 ≤ q
  product : marked S x ≤ exp q
  denominator : ∃ n : ℕ, 0 < n ∧ log n ≤ Module.finrank ℚ K * q ∧ Away S ((n : K) * x)

theorem ScalarCost.of_height (S : Marks K) {q : ℝ} {x : K} (hx : height x ≤ q) :
    ScalarCost S x q := by
  refine ⟨(height_nonneg _).trans hx, (marked_le _ _).trans (exp_le_exp.mpr hx), ?_⟩
  obtain ⟨n, hn, hle, hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  refine ⟨n, hn.bot_lt, ?_, Away.of_integral S hi⟩
  have hdeg : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [height_eq, div_le_iff₀ hdeg] at hx
  rw [mul_comm]
  exact (log_le_log (by positivity) hle).trans hx

theorem ScalarCost.of_unit (S : Marks K) {x : K} (hx : x ≠ 0)
    (hu : ∀ v ∉ S, v.abv x = 1) : ScalarCost S x 0 := by
  refine ⟨le_rfl, by rw [marked_eq_one S hx hu, exp_zero], 1, one_pos, by simp, ?_⟩
  rw [Nat.cast_one, one_mul]
  exact fun v hv => (hu v hv).le

theorem IsAuxUnit.abv_eq_one {F : IntermediateField ℚ ℂ} [NumberField F]
    {m : ℕ} {x : F} (hx : IsAuxUnit m (x : ℂ))
    {S : Marks F} (hm : ∀ v ∉ S, v.abv (m : F) = 1) :
    ∀ v ∉ S, v.abv x = 1 := by
  obtain ⟨hn, a, hi, hj⟩ := hx
  have h1 : IsIntegral ℤ ((m : F) ^ a * x) := by
    rw [← isIntegral_algHom_iff (F.val.toRingHom.toIntAlgHom) F.val.injective]
    simpa using hi
  have h2 : IsIntegral ℤ ((m : F) ^ a * x⁻¹) := by
    rw [← isIntegral_algHom_iff (F.val.toRingHom.toIntAlgHom) F.val.injective]
    simpa using hj
  intro v hv
  have hle := Away.of_integral S h1 v hv
  have hge := Away.of_integral S h2 v hv
  simp only [map_mul, map_pow, hm v hv, one_pow, one_mul, map_inv₀] at hle hge
  have hpos : 0 < v.abv x := v.abv.pos (fun he => hn (by simp [he]))
  exact hle.antisymm ((inv_le_one₀ hpos).mp hge)

end OrbitProof
