module

public import OrbitProof.Estimates.ScalarStage
public import OrbitProof.Estimates.ScalarSpec
public import OrbitProof.Filtration.Growth
public import OrbitProof.Orbit.Conjugates
public import OrbitProof.Orbit.Subsequence

/-! # Scalar non-cancellation with an unrestricted normalizing sequence -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real TensorProduct MvPolynomial Module
open scoped Classical

/-- This choice does not use the second group of variables, their number,
their heights, their degree bound or the coefficients of a polynomial. -/
theorem scalarThreshold {θ : ℝ} (hθ : 0 < θ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ 2 * B * η < θ / 2 := by
  let η := θ / (8 * (B + 1))
  have hη : 0 < η := by unfold η; positivity
  have he : η * (8 * (B + 1)) = θ := div_mul_cancel₀ _ (by positivity)
  exact ⟨η, hη, by nlinarith⟩

theorem scalarContradiction {θ B η d₀ d₁ : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B) (hη : 0 < η)
    (hsmall : 2 * B * η < θ / 2) (hd : 0 < d₀) (hg : d₁ ≤ 2 * d₀)
    (h : d₀ * θ ≤ d₁ * (B * η)) : False := by
  have hu := h.trans (mul_le_mul_of_nonneg_right hg (mul_nonneg hB hη.le))
  nlinarith [mul_lt_mul_of_pos_left hsmall hd, mul_pos hd hθ]

/-- The scalar theorem for the original variables. All their conjugates are
added internally, with the first group fixed before asking for precision. -/
theorem scalarEstimate {Ω : IntermediateField k ℂ} (hΩ : ST Ω) : ScalarBound Ω := by
  intro F _ _ Y _ D m hm θ hθ
  have : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let G := F ≃ₐ[ℚ] F
  let : Fintype Y := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite _
  obtain ⟨l⟩ := degreeStages (Fintype.card (G × Y)) D 0 (δ := 1) one_pos
  let L := l.mid 0
  let B := blockFactor F (G × Y) * ((L : ℝ) + D)
  have hB : 0 ≤ B := mul_nonneg (blockFactor_pos _ _).le (by positivity)
  obtain ⟨η, hη, hsmall⟩ := scalarThreshold hθ hB
  refine ⟨η, hη, ?_⟩
  intro Z _ U A _ p c N y z b p₀ hp hN hy hz hb hP hlim hv
  let : Fintype Z := Fintype.ofFinite _
  obtain ⟨q⟩ := degreeStages (Fintype.card (G × Z)) U 0 (δ := 1) one_pos
  let P := q.mid 0
  let Y' : ℕ → (G × Y) → F := fun n => allConjugates (y n)
  let Z' : ℕ → (G × Z) → F := fun n => allConjugates (z n)
  obtain ⟨φ, hφ, M, _, _, τ, X, hX⟩ :=
    stabilize_field (fun n => Sum.elim (Y' n) (Z' n))
  let y₀ := fun i => X (.inl i)
  let z₀ := fun j => X (.inr j)
  have ht := hφ.tendsto_atTop
  let f := fun a n => (eval (Sum.elim (y (φ n)) (z (φ n))) (p a) : ℂ)
  have hy' : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (Y' (φ n) i : ℂ) ≤ η * N (φ n) :=
    (ht.eventually hy).mono fun n hn => allConjugates_height _ _ hn
  have hz' (j : G × Z) : IsAux m (N ∘ φ) (fun n => (Z' (φ n) j : ℂ)) :=
    (allConjugates_aux z hz j).subseq ht
  have hpol (v : InfinitePlace F) :
      ∃ r : A → MvPolynomial ((G × Y) ⊕ (G × Z)) F, (∀ a, BiBound D U (r a)) ∧
      ∀ a n, v.embedding (eval (Sum.elim (Y' (φ n)) (Z' (φ n))) (r a)) = f a n := by
    obtain ⟨σ, hσ⟩ := recover_eval (Y := Y) (Z := Z) v.embedding
    exact ⟨fun a => conjugatePoly σ (p a), fun a => (hp a).conjugate σ,
      fun a n => hσ (p a) (y (φ n)) (z (φ n))⟩
  have h := scalarStage hΩ hm (hN.comp ht) hη.le (y := y₀) (z := z₀)
    (y' := Y' ∘ φ) (z' := Z' ∘ φ) τ (fun i => hX (.inl i)) (fun j => hX (.inr j))
    hy' hz' L P c f hpol (b := b ∘ φ) (ht.eventually hb) hP (hlim.comp ht) (ht.eventually hv)
  have hg := stage_bound F y₀ z₀ (δ := 1) one_pos l q 0
  rw [l.next 0, q.next 0, zero_mul, zero_mul, add_zero, add_zero, one_add_one_eq_two] at hg
  exact scalarContradiction hθ hB hη hsmall
    (by exact_mod_cast biSpan_pos F y₀ z₀ L P) hg h

end OrbitProof
