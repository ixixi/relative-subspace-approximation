module

public import OrbitProof.Orbit.Basic
public import OrbitProof.Pivot.Limit

/-! # Scalar non-cancellation, with the quantifiers in order -/

@[expose] public section

namespace OrbitProof
open Filter NumberField MvPolynomial TensorProduct

/-- The threshold is chosen before the auxiliary block and its degree.
There is no size or algebraicity condition on the normalizing sequence. -/
def ScalarBound (Ω : IntermediateField k ℂ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (Y : Type) [Finite Y] (D m : ℕ), 0 < m →
    ∀ θ : ℝ, 0 < θ → ∃ η : ℝ, 0 < η ∧
    ∀ (Z : Type) [Finite Z] (U : ℕ) (ι : Type) [Fintype ι]
      (f : ι → MvPolynomial (Y ⊕ Z) K) (c : ι → Ω)
      (N : ℕ → ℝ) (y : ℕ → Y → K) (z : ℕ → Z → K) (b : ℕ → ℂ)
      (P : Ω ⊗[k] ℂ),
    (∀ i, BiBound D U (f i)) →
    Tendsto N atTop atTop →
    (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n) →
    (∀ j, IsAux m N (fun n => (z n j : ℂ))) →
    (∀ᶠ n in atTop, b n ≠ 0) →
    P ≠ 0 →
    TensorTendsto (fun n => ∑ i, c i ⊗ₜ[k]
      ((eval (Sum.elim (y n) (z n)) (f i) : ℂ) / b n)) P →
    (∀ᶠ n in atTop, ‖∑ i, (c i : ℂ) * (eval (Sum.elim (y n) (z n)) (f i) : ℂ)‖ ≤
      ‖b n‖ * Real.exp (-θ * N n)) → False

end OrbitProof
