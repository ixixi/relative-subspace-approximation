module

public import OrbitProof.Matrix.Rank
public import OrbitProof.Algebra.Transfer
public import OrbitProof.Algebra.Rows

/-! Passing from the numerical determinant condition to all real restrictions. -/

@[expose] public noncomputable section
namespace OrbitProof

open Matrix Products

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}

theorem R0.realRank (hΩ : Ω.LinearDisjoint orbitField) (hx : R0 X) :
    FormalRank (sharp hΩ) (rightScalar Ω) X := by
  intro R f d C hc
  exact R0.transfer hΩ hx _ (col_map Complex.ofRealHom hc)

theorem R0.allRanks (hΩ : Ω.LinearDisjoint orbitField) (hx : R0 X) :
    AllRanks (sharp hΩ) (rightScalar Ω) X :=
  ⟨hx.realRank hΩ,fun s ↦ (hx.rows s).realRank hΩ⟩

end OrbitProof
