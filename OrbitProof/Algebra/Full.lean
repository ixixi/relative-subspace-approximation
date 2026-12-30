module

public import OrbitProof.Algebra.Disjoint
public import OrbitProof.Algebra.Sharp

/-! Separation over the perturbation field and its algebraic closure. -/

public section

namespace OrbitProof

theorem separationFull {Ω : IntermediateField k ℂ} (hΩ : ST Ω) :
    Ω.LinearDisjoint orbitField ∧ (composite Ω).LinearDisjoint orbitClosure ∧
    composite Ω ⊓ orbitClosure = ⊥ := by
  have h := separation hΩ
  have h' := composite_disjoint h
  exact ⟨h, h', h'.inf_eq_bot⟩

end OrbitProof
