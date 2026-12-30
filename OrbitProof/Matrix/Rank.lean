module

public import OrbitProof.Matrix.Bases
public import OrbitProof.Matrix.ProductSpec

/-! The weak weighted statement and the ranks used in the product arguments. -/

@[expose] public noncomputable section
namespace OrbitProof

open Products

variable {F T : Type} [Field F] [Field T]

/-- W alone, without simultaneous rank loss. -/
def WeakWeightBound (e : F →+* ℂ) (χ : F →+* T) (ρ : ℂ →+* T) : Prop :=
  ∀ {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] {S : Finset ℕ}
    {a : ℕ → D → ℤ} {a₀ : D → ℝ} {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ},
    WeightData e S a a₀ L w t β →
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R) (C : Matrix D R ℝ),
      LimitPlane a a₀ C ∧ WeightInequality χ ρ L w t β C

theorem WeightBound.weak {e : F →+* ℂ} {χ : F →+* T} {ρ : ℂ →+* T}
    (h : WeightBound e χ ρ) : WeakWeightBound e χ ρ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ ha
  obtain ⟨R,f,d,n,C,hc,hw,-⟩ := h ha
  exact ⟨R,f,d,n,C,hc,hw⟩

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def FormalRank (χ : F →+* T) (ρ : ℂ →+* T) (X : Matrix I J F) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] (C : Matrix (J ⊕ I) R ℝ),
    LinearIndependent ℝ C.col →
      ((Matrix.fromCols X (-1)).map χ * C.map (onReal ρ)).rank =
        min (Fintype.card R) (Fintype.card I)

def AllRanks (χ : F →+* T) (ρ : ℂ →+* T) (X : Matrix I J F) : Prop :=
  FormalRank χ ρ X ∧
    ∀ s : Finset I, FormalRank χ ρ (X.submatrix (fun i : s ↦ i.val) id)

end OrbitProof
