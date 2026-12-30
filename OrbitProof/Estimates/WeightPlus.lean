module

public import OrbitProof.Estimates.Weight
public import OrbitProof.Estimates.RankLoss

/-! # Simultaneous weighted inequality and rank loss -/

public section
namespace OrbitProof

/-- W and W+ on one and the same real plane. -/
theorem weightAndRank {Ω : IntermediateField k ℂ} (hΩ : ST Ω) :
    WeightBound (composite Ω).val.toRingHom (sharp (separation hΩ)) (rightScalar Ω) := by
  intro D I _ _ _ S x x₀ L v s β hx
  obtain ⟨R,_,_,_,C,hc,hW,hP⟩ := weightedWitness hΩ (scalarEstimate hΩ).rankThreshold hx
  exact ⟨R,inferInstance,inferInstance,inferInstance,C,hc,hW,hP trivial⟩

end OrbitProof
