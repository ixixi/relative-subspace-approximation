module

public import Mathlib

/-! Rank on planes of arbitrary dimension from the square test. -/

public section

namespace OrbitProof

open Matrix Module

variable {K T I R D : Type} [Field K] [Field T] [Fintype I] [Fintype R] [Fintype D]

/-- Insert the given columns into a prescribed intermediate dimension. -/
theorem extend_columns (C : Matrix D R K) (hC : LinearIndependent K C.col)
    (h₁ : Fintype.card R ≤ Fintype.card I) (h₂ : Fintype.card I ≤ Fintype.card D) :
    ∃ (B : Matrix D I K) (e : R → I), Function.Injective e ∧ LinearIndependent K B.col ∧
      C = B.submatrix id e := by
  classical
  let b := Module.Basis.extend hC.linearIndepOn_id
  let S := hC.linearIndepOn_id.extend (Set.subset_univ (Set.range C.col))
  let : Fintype S := Fintype.ofFinite _
  let f : R → S := fun i => ⟨C.col i, Module.Basis.subset_extend hC.linearIndepOn_id
    (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun i j h => hC.injective (congrArg Subtype.val h)
  have hb : Fintype.card S = Fintype.card D := by
    rw [← finrank_eq_card_basis b, finrank_pi]
  obtain ⟨s, hs, _, hsI⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (Finset.univ.image f))
    ((Finset.card_image_le.trans (Finset.card_univ.le)).trans h₁)
    (by rw [Finset.card_univ, hb]; exact h₂)
  let g : I ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hsI])
  let e (i : R) := g.symm ⟨f i, hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  let B : Matrix D I K := Matrix.of fun d i => b (g i).val d
  refine ⟨B, e, ?_, b.linearIndependent.comp (fun i => (g i).val)
    (Subtype.val_injective.comp g.injective), ?_⟩
  · intro i j h
    exact hf (congrArg Subtype.val (g.symm.injective h))
  · ext d i
    simp [B, e, b, f]

theorem rank_on_planes [DecidableEq I] (D₀ : Matrix I D T) (ρ : K →+* T)
    (hD : Fintype.card I ≤ Fintype.card D)
    (test : ∀ B : Matrix D I K, LinearIndependent K B.col → (D₀ * B.map ρ).det ≠ 0)
    (C : Matrix D R K) (hC : LinearIndependent K C.col) :
    (D₀ * C.map ρ).rank = min (Fintype.card R) (Fintype.card I) := by
  classical
  rcases le_total (Fintype.card R) (Fintype.card I) with h | h
  · obtain ⟨B, e, he, hb, rfl⟩ := extend_columns C hC h hD
    rw [min_eq_left h, ← rank_transpose]
    have hi := (linearIndependent_cols_of_det_ne_zero (test B hb)).comp e he
    apply LinearIndependent.rank_matrix
    exact hi
  · rw [min_eq_right h]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    have hi : LinearIndependent K (C.submatrix id e).col := hC.comp e e.injective
    have hu := test _ hi
    apply le_antisymm (rank_le_card_height _)
    refine le_trans ?_ ((D₀ * C.map ρ).rank_submatrix_le id e)
    exact (rank_of_det_ne_zero (show ((D₀ * C.map ρ).submatrix id e).det ≠ 0 from hu)).ge

end OrbitProof
