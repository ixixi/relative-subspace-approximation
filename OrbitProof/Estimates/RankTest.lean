module

public import OrbitProof.Estimates.TestRows
public import OrbitProof.Filtration.Plane

/-! # The additional rank test on an already fixed chart -/

@[expose] public section
namespace OrbitProof

open Filter Matrix NumberField
open scoped TensorProduct

/-- A uniform rank test. The low relations and the second variable block
are quantified after the height threshold. -/
def RankTest (Ω : IntermediateField k ℂ) (K : IntermediateField ℚ ℂ)
    (Y : Type) [Fintype Y] (dmax m : ℕ) (δ η : ℝ) : Prop :=
  ∀ {Z I J D M A : Type} [Fintype Z] [Fintype I] [Fintype J] [Fintype D] [Fintype A]
    [DecidableEq I] [DecidableEq J] [Field M] [Algebra K M]
    {τ : M →ₐ[K] SeqGerm K} {W : Matrix J D M} {w : ℕ → Matrix J D K}
    {a : D → M} {x : ℕ → D → ℤ} (g : MovingChart τ W w a (fun n j => (x n j : K)) I)
    {d t l p : ℕ} {y₀ : Y → M} {z₀ : Z → M} {y : ℕ → Y → K} {z : ℕ → Z → K}
    {weight : I → ℝ} {c : I → D → A → Ω} {f : I → D → A → ℕ → ℂ}
    {b : ℕ → ℂ} {P₀ : Matrix I D (Ω ⊗[k] ℂ)},
    Fintype.card I * d + Fintype.card J * l ≤ dmax →
    (∀ i, τ (y₀ i) = germMap K (fun n => y n i)) →
    (∀ j, τ (z₀ j) = germMap K (fun n => z n j)) →
    Represents τ W w →
    (∀ j i, W j i ∈ biSpan K y₀ z₀ l p) →
    Tendsto (fun n => vecHeight (x (g.φ n))) atTop atTop →
    Tendsto (fun n => (scaleNat (x (g.φ n)) : ℝ)) atTop atTop →
    (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y (g.φ n) i : ℂ) ≤ η * scaleNat (x (g.φ n))) →
    (∀ j, IsAux m (fun n => scaleNat (x (g.φ n))) (fun n => (z (g.φ n) j : ℂ))) →
    TestRows d t (y ∘ g.φ) (z ∘ g.φ) (x ∘ g.φ) weight g.L c f b P₀ →
    (∀ i, δ ≤ weight i) → False

/-- The optional conclusion is used only for the simultaneous statement. -/
def RankThreshold (Ω : IntermediateField k ℂ) (rank : Prop) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (Y : Type) [Fintype Y] (dmax m : ℕ), 0 < m → ∀ δ : ℝ, 0 < δ →
    ∃ η : ℝ, 0 < η ∧ (rank → RankTest Ω K Y dmax m δ η)

theorem RankThreshold.weak (Ω : IntermediateField k ℂ) : RankThreshold Ω False :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, False.elim⟩

end OrbitProof
