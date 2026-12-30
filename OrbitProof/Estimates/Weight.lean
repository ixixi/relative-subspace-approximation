module

public import OrbitProof.Estimates.Witness
public import OrbitProof.Algebra.Disjoint
public import OrbitProof.Matrix.Rank

/-! # W and the choice of a common witness for additional conclusions -/

public section
namespace OrbitProof

open Filter NumberField
open scoped Classical

variable {Ω : IntermediateField k ℂ}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem weightedWitness (hΩ : ST Ω) {rank : Prop} (htest : RankThreshold Ω rank)
    {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] {S : Finset ℕ}
    {x : ℕ → D → ℤ} {x₀ : D → ℝ} {L : Matrix I D (composite Ω)} {v : I → ℝ} {s β : D → ℝ}
    (hx : WeightData (composite Ω).val.toRingHom S x x₀ L v s β) :
    CommonWitness rank (separation hΩ) x x₀ L v s β := by
  obtain ⟨a,A,_,c,u,hc⟩ := clearRows (separation hΩ) (mixedRows L)
  obtain ⟨K,_,_,m,hm,Y,_,d,C,hC,approx⟩ :=
    joint_approximation (u := fun α => (u α : ℂ)) (fun α => (u α).prop)
  let G := K ≃ₐ[ℚ] K
  let : Fintype G := Fintype.ofFinite _
  let : Fintype Y := Fintype.ofFinite _
  obtain ⟨T,hT,hmax⟩ := maxPrecision (rowWeight v s)
  obtain ⟨ξ,hξ,hgap⟩ := uniformGap (rowWeight v s) (fun j => s j - β j)
  obtain ⟨μ,hμ,hpos⟩ := smallestPositive (rowWeight v s)
  obtain ⟨δ,hδ,hδ'⟩ := chooseRatio (Fintype.card D) hξ
  obtain ⟨p⟩ := degreeStages (Fintype.card (G × Y)) d (Fintype.card D) hδ
  let lmax := p.low (Fintype.card D)
  obtain ⟨η₀,hη₀,hex⟩ := htest K (G × Y) (Fintype.card D * (d+lmax)) m hm μ hμ
  obtain ⟨σ,hσ,hσ',hle,hsmall⟩ :=
    choosePrecision hξ hδ' hη₀ hC (blockFactor K (G × Y) * lmax)
  obtain ⟨Z,_,t,P,φ,y,z,hφ,hp,ha,hh,happ⟩ :=
    (approx σ hσ hσ' T hT).fixed hx.scale_nat
  apply CommonWitness.restore (φ := φ)
  exact (hx.subseq hφ.tendsto_atTop).witness (y := y) (z := z)
    hΩ (separation hΩ) hc hm (mul_pos hC hσ).le hle hξ hδ
    hgap hpos hT (fun i => by linarith [hmax i]) p hsmall hex hp hh ha happ

/-- The route to W without the determinant estimate. -/
theorem weight (hΩ : ST Ω) :
    WeakWeightBound (composite Ω).val.toRingHom (sharp (separation hΩ)) (rightScalar Ω) := by
  intro D I _ _ _ S x x₀ L v s β hx
  obtain ⟨R,_,_,_,C,hc,hW,_⟩ := weightedWitness hΩ (RankThreshold.weak Ω) hx
  exact ⟨R,inferInstance,inferInstance,inferInstance,C,hc,hW⟩

end OrbitProof
