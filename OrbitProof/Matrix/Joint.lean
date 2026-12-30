module

public import OrbitProof.Matrix.Mixed

/-! The simultaneous rank and extension by coordinate rows only. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Matrix Finset Module Submodule

variable {D I R F T : Type} [Fintype D] [Fintype I] [Fintype R]
    [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {L : Matrix I D F}
    {C : Matrix D R ℝ}

theorem joint_rank {P : Finset I} {J : Finset D} {u : ℕ} {N : Matrix R (Fin u) ℝ}
    (hv : LinearIndepOn ℝ C.row J) (hj : J.card + u = Fintype.card R)
    (hk : C.submatrix (fun j : J ↦ j.val) id * N = 0)
    (h : ((L.map χ * C.map (onReal ρ) * N.map (onReal ρ)).submatrix
      (fun i : P ↦ i.val) id).rank = min u P.card) :
    finrank T (span T (tests χ ρ L C '' (P.disjSum J : Set (I ⊕ D)))) =
      J.card + min u P.card := by
  let A : Matrix I (Fin u) T := L.map χ * C.map (onReal ρ) * N.map (onReal ρ)
  obtain ⟨Q,hQ,hQi,hQs⟩ := basis_rows A.row P
  have hq : Q.card = min u P.card := by
    rw [card_rows hQi, hQs, Set.image_eq_range]
    rw [rank_eq_finrank_span_row] at h
    exact h
  have hi := mixed_indep (χ := χ) (ρ := ρ) (L := L) hv hk hQi
  obtain ⟨V,hV,hV',hVi,hVs⟩ := extend_rows _ _ (P.disjSum J) hi
    (disjSum_mono hQ (Subset.refl _))
  rw [← hVs, ← card_rows hVi]
  have h₁ := card_le_card hV
  have h₂ := card_le_card hV'
  have h₃ := hVi.linearIndependent.fintype_card_le_finrank
  change Fintype.card V ≤ finrank T (R → T) at h₃
  rw [Fintype.card_coe,finrank_pi] at h₃
  rw [card_disjSum] at h₁ h₂
  omega

theorem by_coordinates {P : Finset I} {J : Finset D} (hc : LinearIndependent ℝ C.col)
    (hi : LinearIndepOn T (tests χ ρ L C) (P.disjSum J)) :
    ∃ V : Finset (I ⊕ D), P.disjSum J ⊆ V ∧ V.toLeft = P ∧
      LinearIndepOn T (tests χ ρ L C) V ∧ V.card = Fintype.card R := by
  obtain ⟨V,hV,hV',hVi,hVs⟩ := extend_rows _ _ (P.disjSum univ) hi
    (disjSum_mono (Subset.refl _) (subset_univ _))
  have hf : span T (tests χ ρ L C '' (V : Set (I ⊕ D))) = ⊤ := by
    rw [hVs]
    apply top_unique
    rw [← full_span (col_map (onReal ρ) hc)]
    apply span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨.inr j, inr_mem_disjSum.mpr (mem_univ _),rfl⟩
  refine ⟨V,hV,?_,hVi,card_basis hVi hf⟩
  ext i
  exact ⟨fun h ↦ inl_mem_disjSum.mp (hV' (mem_toLeft.mp h)),
    fun h ↦ mem_toLeft.mpr (hV (inl_mem_disjSum.mpr h))⟩

end OrbitProof.Products
