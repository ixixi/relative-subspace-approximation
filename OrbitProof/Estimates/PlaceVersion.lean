module

public import OrbitProof.Estimates.Scalar
public import OrbitProof.Orbit.Places

/-! # Costs and scalar non-cancellation with an arbitrary finite set of places -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset MvPolynomial
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped TensorProduct Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {Ω : IntermediateField k ℂ}
    {Y Z : Type} {N : ℕ → ℝ} {S : Marks K}

/-- An auxiliary sequence specified directly by its places. -/
def PlaceAux (S : Marks K) (N : ℕ → ℝ) (z : ℕ → K) : Prop :=
  (∃ C : ℝ, ∀ᶠ n in atTop, (z n ≠ 0 ∧ ∀ v ∉ S, v.abv (z n) = 1) ∧ height (z n) ≤ C*N n) ∨
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, height (z n) ≤ ε * N n

theorem PlaceAux.encode (S : Marks K) :
    ∃ m : ℕ, 0 < m ∧ ∀ (N : ℕ → ℝ) (z : ℕ → K), PlaceAux S N z →
      IsAux m N (fun n => (z n : ℂ)) := by
  obtain ⟨m,hm,he⟩ := integer_of_places S.finite
  refine ⟨m,hm,?_⟩
  intro N z hz
  rcases hz with ⟨C,h⟩ | h
  · refine .inl ⟨C, ?_⟩
    filter_upwards [h] with n hn
    rw [absLogHeight_coe]
    exact ⟨he _ hn.1.1 (fun v hv => hn.1.2 (.fin v) (fun h => hv ((S.mem_fin v).mp h))),hn.2⟩
  · exact .inr (fun ε hε => by simpa only [absLogHeight_coe] using h ε hε)

theorem PlaceAux.cost {z : ℕ → K} (hz : PlaceAux S N z) (hN : Tendsto N atTop atTop) :
    ∃ q : ℕ → ℝ, (∀ n, ScalarCost S (z n) (q n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, q n ≤ ε * N n := by
  rcases hz with ⟨_,h⟩ | h
  · let U (n : ℕ) := z n ≠ 0 ∧ ∀ v ∉ S, v.abv (z n) = 1
    refine ⟨fun n => if U n then 0 else height (z n), fun n => ?_, fun ε hε => ?_⟩
    · dsimp only
      split
      next h => exact .of_unit S h.1 h.2
      next => exact .of_height S le_rfl
    · filter_upwards [h, hN.eventually (eventually_ge_atTop 0)] with n hn hn'
      rw [ite_eq_left (show U n from hn.1)]
      exact mul_nonneg hε.le hn'
  · exact ⟨fun n => height (z n),fun _ => .of_height S le_rfl,h⟩

theorem marked_exp (S : Marks K) {x : K} (hx : x ≠ 0) :
    marked S x = exp (∑ v : S, v.val.weight * log (v.val.abv x)) := by
  rw [exp_sum]
  apply prod_congr rfl
  intro v _
  rw [mul_comm, ← Real.rpow_def_of_pos (v.val.abv.pos hx)]

/-- The logarithmic form of the cost bound, with exactly the given
places and one denominator sequence chosen before the error. -/
theorem columnCostAtPlaces [Fintype Y] [Fintype Z] (S : Marks K)
    (hN : Tendsto N atTop atTop) {η : ℝ} (hη : 0 ≤ η)
    {y : ℕ → Y → K} {z : ℕ → Z → K}
    (hy : ∀ᶠ n in atTop, ∀ i, height (y n i) ≤ η * N n)
    (hz : ∀ j, PlaceAux S N (fun n => z n j)) (L P : ℕ) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ a ∈ exponentBox Y Z L P, Away S ((D n : K) * biMon (y n) (z n) a) ∧
        (biMon (y n) (z n) a ≠ 0 → (∑ v : S, v.val.weight *
          log (v.val.abv ((D n : K) * biMon (y n) (z n) a))) ≤
            (blockFactor K Y * L * η + ε) * N n) := by
  choose q hq he using fun j => (hz j).cost hN
  choose D hD hd using fun n => jointCost L P
    (fun i => ScalarCost.of_height S (le_refl (height (y n i)))) (fun j => hq j n)
  refine ⟨D, hD, ?_⟩
  intro ε hε
  let B := blockFactor K Z * P
  have hB : 0 ≤ B := mul_nonneg (blockFactor_pos _ _).le (Nat.cast_nonneg _)
  let δ := ε / (B+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hle : B * δ ≤ ε := by
    linarith [show δ*(B+1) = ε from div_mul_cancel₀ _ (by positivity)]
  filter_upwards [hy, eventually_all.mpr (fun j => he j δ hδ),
    hN.eventually (eventually_ge_atTop 0)] with n hn hn' hp
  intro a ha
  obtain ⟨hi,hb⟩ := (hd n _ _ (mul_nonneg hη hp) (mul_nonneg hδ.le hp) hn hn').2 a ha
  refine ⟨hi,fun h => ?_⟩
  rw [marked_exp S (mul_ne_zero (Nat.cast_ne_zero.mpr (hD n).ne') h), exp_le_exp] at hb
  refine hb.trans ?_
  rw [add_mul, mul_assoc _ η, ← mul_assoc _ δ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hp)

/-- The threshold is fixed using only the first degree bound.
There is no prescribed bound on the second degree. -/
theorem scalarEstimateAtPlaces (hΩ : ST Ω) [IsGalois ℚ K] (S : Marks K)
    (Y : Type) [Finite Y] (d : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (Z : Type) [Finite Z] (A : Type) [Fintype A]
      (p : A → MvPolynomial (Y ⊕ Z) K) (c : A → Ω)
      (N : ℕ → ℝ) (y : ℕ → Y → K) (z : ℕ → Z → K) (b : ℕ → ℂ) (P₀ : Ω ⊗[k] ℂ),
      (∀ i, weightedTotalDegree (Sum.elim (fun _ => 1) (fun _ => 0)) (p i) ≤ d) →
      Tendsto N atTop atTop →
      (∀ᶠ n in atTop, ∀ i, height (y n i) ≤ η * N n) →
      (∀ j, PlaceAux S N (fun n => z n j)) →
      (∀ᶠ n in atTop, b n ≠ 0) →
      P₀ ≠ 0 →
      TensorTendsto (fun n => ∑ i, c i ⊗ₜ[k]
        ((eval (Sum.elim (y n) (z n)) (p i) : ℂ) / b n)) P₀ →
      (∀ᶠ n in atTop, ‖∑ i, (c i : ℂ) * (eval (Sum.elim (y n) (z n)) (p i) : ℂ)‖ ≤
        ‖b n‖ * exp (-θ * N n)) → False := by
  obtain ⟨m,hm,henc⟩ := PlaceAux.encode S
  obtain ⟨η,hη,hs⟩ := scalarEstimate hΩ K Y d m hm θ hθ
  refine ⟨η,hη,?_⟩
  intro Z _ A _ p c N y z b P₀ hdeg hN hy hz
  let u (i : A) := weightedTotalDegree (Sum.elim (fun _ => 0) (fun _ => 1)) (p i)
  exact hs Z (univ.sup u) A p c N y z b P₀
    (fun i => ⟨hdeg i, le_sup (f := u) (mem_univ i)⟩)
    hN (by simpa only [absLogHeight_coe] using hy) (fun j => henc _ _ (hz j))

end OrbitProof
