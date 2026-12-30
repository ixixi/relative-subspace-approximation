module

public import OrbitProof.Algebra.Composite

/-! The determinant condition applies to every full-rank matrix with
entries algebraic over the perturbation field, in the given complex embedding. -/

@[expose] public noncomputable section

namespace OrbitProof

variable {Ω : IntermediateField k ℂ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- The columns are ordered as the denominator block followed by the numerators. -/
def errorMatrix (X : Matrix I J (composite Ω)) : Matrix I (J ⊕ I) (composite Ω) :=
  Matrix.fromCols X (-1)

/-- R0, in the numerical embedding. -/
def R0 (X : Matrix I J (composite Ω)) : Prop :=
  ∀ C : Matrix (J ⊕ I) I orbitClosure, LinearIndependent orbitClosure C.col →
    ((errorMatrix X).map (fun x => (x : ℂ)) * C.map (fun x => (x : ℂ))).det ≠ 0

end OrbitProof
