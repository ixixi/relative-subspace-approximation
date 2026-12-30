module

public import OrbitProof.Estimates.Residual
public import OrbitProof.Estimates.Rows
public import OrbitProof.Orbit.Conjugates
public import OrbitProof.Pivot.DetPolynomial

/-! # One choice of polynomials for the archimedean and determinant estimates -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter MvPolynomial Matrix
open scoped Classical TensorProduct Topology

variable {Ω : IntermediateField k ℂ} {K : IntermediateField ℚ ℂ}
    {D I R A Y Z : Type} [Fintype D] [Fintype R] [DecidableEq R] [Fintype A]
    {d t : ℕ} {y : ℕ → Y → K} {z : ℕ → Z → K} {x : ℕ → D → ℤ}
    {weight : R → ℝ} {C : Matrix D R ℝ}
    {c : R → D → A → Ω} {f : R → D → A → ℕ → ℂ} {b : ℕ → ℂ}
    {P₀ : Matrix R D (Ω ⊗[k] ℂ)}

structure TestRows (d t : ℕ) (y : ℕ → Y → K) (z : ℕ → Z → K) (x : ℕ → D → ℤ)
    (weight : R → ℝ) (C : Matrix D R ℝ) (c : R → D → A → Ω)
    (f : R → D → A → ℕ → ℂ) (b : ℕ → ℂ) (P₀ : Matrix R D (Ω ⊗[k] ℂ)) : Prop where
  poly : ∀ σ : K →+* ℂ, ∃ p : A → MvPolynomial (Y ⊕ Z) K,
    (∀ α, BiBound d t (p α)) ∧
      ∀ i j α n, σ (eval (Sum.elim (y n) (z n)) (p α)) = f i j α n
  nonzero : ∀ᶠ n in atTop, b n ≠ 0
  limit : ∀ i j, TensorTendsto
    (fun n => normalizeRight (formalRows (k := k) c f n) (b n) i j) (P₀ i j)
  det : (P₀ * rightMatrix k Ω (C.map Complex.ofReal)).det ≠ 0
  residual : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ‖∑ j, (∑ α, (c i j α : ℂ) * f i j α n) * (x n j : ℂ)‖ ≤
      ‖b n‖ * Real.exp ((1 - weight i + ε) * scaleNat (x n))

theorem TestRows.tensorPolynomial (h : TestRows d t y z x weight C c f b P₀) (i : R) (j : D) :
    TensorPolynomial (fun n => Sum.elim (y n) (z n)) d t
      (fun n => formalRows (k := k) c f n i j) := by
  obtain ⟨p, hp, he⟩ := h.poly K.val.toRingHom
  refine ⟨A, inferInstance, c i j, p, hp, .of_forall (fun n => ?_)⟩
  exact Finset.sum_congr rfl fun α _ => congrArg (fun u => c i j α ⊗ₜ[k] u) (he i j α n).symm

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem TestRows.tensorResidual (h : TestRows d t y z x weight C c f b P₀) (i : R)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
    ‖((formalRows (k := k) c f n).map (tensorValue Ω) *ᵥ fun j => (x n j : ℂ)) i‖ ≤
      ‖b n‖ * Real.exp ((1 - weight i + ε) * scaleNat (x n)) := by
  filter_upwards [h.residual i ε hε] with n hn
  simpa only [formalRows, Matrix.map_apply, Matrix.mulVec, dotProduct, of_apply, map_sum,
    tensorValue_tmul] using hn

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem WeightData.testRows [NumberField K] [IsGalois ℚ K] [DecidableEq D]
    (hs : Ω.LinearDisjoint orbitField)
    {S : Finset ℕ} {x₀ : D → ℝ} {L : Matrix I D (composite Ω)} {w : I → ℝ} {s β : D → ℝ}
    (h : WeightData (composite Ω).val.toRingHom S x x₀ L w s β)
    {a : composite Ω} {c' : I ⊕ D → D → A → Ω} {u : A → orbitField}
    (hc : ClearedRows (mixedRows L) a c' u)
    {T : ℝ} (hT : 1 ≤ T) (hmax : ∀ i, rowWeight w s i ≤ T)
    {P : Formula K Y Z A} (hp : P.Bounded d t)
    (happ : ∀ᶠ n in atTop, P.Approx (y n) (z n) (fun α => (u α : ℂ))
      (Real.exp (-T * scaleNat (x n))))
    (g : R ↪ I ⊕ D) (hdet : (restrictedRows (sharp hs) (rightScalar Ω) L C g).det ≠ 0) :
    ∃ f b P₀, TestRows d t (fun n => allConjugates (y n)) (fun n => allConjugates (z n))
      x (rowWeight w s ∘ g) C (c' ∘ g) f b P₀ := by
  let b (n : ℕ) : ℂ := eval (Sum.elim (y n) (z n)) P.den
  let F (n : ℕ) (α : A) : ℂ := eval (Sum.elim (y n) (z n)) (P.num α)
  let f := fun (_ : R) (_ : D) (α : A) (n : ℕ) => F n α
  have hb : ∀ᶠ n in atTop, b n ≠ 0 ∧ ∀ α, ‖F n α / b n - (u α : ℂ)‖ ≤
      Real.exp (-T * scaleNat (x n)) := by
    filter_upwards [happ] with n hn
    exact ⟨by simpa [b] using hn.1, hn.2⟩
  refine ⟨f, b, rowTensors (c' ∘ g) u, ?_, hb.mono fun _ h => h.1, ?_,
    (hc.select g).determinant hs C hdet, ?_⟩
  · intro σ
    obtain ⟨ρ, he⟩ := recover_eval (Y := Y) (Z := Z) σ
    exact ⟨fun α => conjugatePoly ρ (P.num α), fun α => (hp.2 α).conjugate ρ,
      fun _ _ α n => he _ _ _⟩
  · intro i j
    have ht (α : A) : Tendsto (fun n => F n α / b n) atTop (𝓝 (u α : ℂ)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hb.mono fun _ h => h.2 α)
        ((exp_accuracy (A := T) (by linarith)).comp h.scale_nat)
    have he := TensorTendsto.sum_tmul (k := k) (c' (g i) j) (u := fun n α => F n α / b n) ht
    refine he.congr ?_
    filter_upwards with n
    simp only [normalizeRight, formalRows, Matrix.smul_apply, smul_eq_mul, of_apply,
      Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Function.comp_apply,
      div_eq_mul_inv, f]
    simp only [mul_comm]
  · intro i
    exact row_residual h.scale (fun j α => (c' (g i) j α : ℂ))
      (fun j => (composite Ω).val.toRingHom (mixedRows L (g i) j)) (fun α => (u α : ℂ)) F b (a : ℂ)
      (hc.complex (g i)) (hmax (g i)) (fun _ hε => h.mixed (g i) hε) hb

end OrbitProof
