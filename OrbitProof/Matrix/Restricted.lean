module

public import OrbitProof.Matrix.Rank
public import OrbitProof.Matrix.Addition
public import OrbitProof.Matrix.Pack

/-! Restricting the augmented system to the kernel of the small coordinates. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Matrix Finset

variable {I J H F T R U : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype R]
    [Fintype U] [DecidableEq I] [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T}

omit [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] in
theorem delete_zero_rows {B : Matrix ((J ⊕ I) ⊕ Option H) U ℝ}
    (hi : LinearIndependent ℝ B.col) (hz : ∀ j k, B (.inr j) k = 0) :
    LinearIndependent ℝ (B.submatrix Sum.inl id).col := by
  apply mulVec_injective_iff.mp
  intro v w hv
  apply mulVec_injective_iff.mpr hi
  funext j
  cases j with
  | inl j => exact congrFun hv j
  | inr j => simp [mulVec,dotProduct,hz]

theorem augmented_rank [DecidableEq U] {X : Matrix I J F} (Y : Matrix I H F) (b : I → F)
    (hr : FormalRank χ ρ X)
    {C : Matrix ((J ⊕ I) ⊕ Option H) R ℝ} (hc : LinearIndependent ℝ C.col)
    {N : Matrix R U ℝ} (hn : LinearIndependent ℝ N.col)
    (hz : ∀ j k, (C*N) (.inr j) k = 0) :
    (((augmented X Y b).submatrix (fun i : (univ : Finset I) ↦ i.val) id).map χ *
        C.map (onReal ρ) * N.map (onReal ρ)).rank = min (Fintype.card U) (univ : Finset I).card := by
  have hi : LinearIndependent ℝ (C*N).col := by
    apply mulVec_injective_iff.mp
    intro v w hv
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hv
    exact mulVec_injective_iff.mpr hn (mulVec_injective_iff.mpr hc hv)
  have hm := hr _ (delete_zero_rows hi hz)
  let e : (univ : Finset I) ≃ I :=
    ⟨Subtype.val, fun i ↦ ⟨i,mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let B : Matrix I U T := (fromCols X (-1)).map χ * ((C*N).submatrix Sum.inl id).map (onReal ρ)
  rw [Matrix.mul_assoc, ← Matrix.map_mul, card_univ]
  refine Eq.trans (congrArg Matrix.rank ?_) ((B.rank_submatrix e (Equiv.refl U)).trans hm)
  ext i u
  change _ = B i.val u
  unfold B
  conv_lhs => rw [mul_apply,Fintype.sum_sum_type]
  simp only [Matrix.map_apply, hz, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

end OrbitProof.Products
