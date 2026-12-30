module

public import OrbitProof.Matrix.Joint

/-! Adding the small coordinate rows to selected positive-weight rows. -/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Module Submodule Finset Products

variable {D I R F T : Type} [Fintype D] [Fintype I] [Fintype R]
  [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {L : Matrix I D F}
  {C : Matrix D R ℝ} {w : I → ℝ} {t β : D → ℝ}

omit [Fintype I] in
theorem Products.choose_slice (C : Matrix D R ℝ) (S : Finset D) :
    ∃ (J : Finset D) (u : ℕ) (N : Matrix R (Fin u) ℝ), J ⊆ S ∧
      LinearIndepOn ℝ C.row J ∧
      span ℝ (C.row '' (J : Set D)) = span ℝ (C.row '' (S : Set D)) ∧
      LinearIndependent ℝ N.col ∧ C.submatrix (fun j : S ↦ j.val) id * N = 0 ∧
      C.submatrix (fun j : J ↦ j.val) id * N = 0 ∧
      J.card + u = Fintype.card R ∧
      (C.submatrix (fun j : S ↦ j.val) id).rank + u = Fintype.card R := by
  obtain ⟨J,hJ,hli,hs⟩ := basis_rows C.row S
  obtain ⟨u,N,hN,hk,hc⟩ := slice (C.submatrix (fun j : S ↦ j.val) id)
  refine ⟨J,u,N,hJ,hli,hs,hN,hk,?_,?_,hc⟩
  · exact Matrix.ext fun j r ↦ congrFun (congrFun hk ⟨j.val,hJ j.property⟩) r
  rw [card_rows hli, hs, Set.image_eq_range]
  rw [rank_eq_finrank_span_row] at hc
  exact hc

variable [DecidableEq D] [DecidableEq R]

/-- The positive rows cannot exhaust the common kernel of the small
coordinates. A full set of denominator coordinates can be chosen afterwards. -/
theorem addWeights
    (hw : WeightInequality χ ρ L w t β C) (hp : PositiveRankLoss χ ρ L w t C)
    (hc : LinearIndependent ℝ C.col) (hb : ∀ j, 0 ≤ β j ∧ t j ≤ 1)
    (P : Finset I) (hpos : ∀ i ∈ P, 0 < w i)
    (hr : ∀ (u : ℕ) (N : Matrix R (Fin u) ℝ), LinearIndependent ℝ N.col →
      (C.submatrix (fun j : ↥(univ.filter (fun j ↦ t j < 1)) ↦ j.val) id).rank + u =
        Fintype.card R →
      (∀ j, t j < 1 → ∀ k, (C*N) j k = 0) →
      ((L.submatrix (fun i : P ↦ i.val) id).map χ *
        C.map (onReal ρ) * N.map (onReal ρ)).rank = min u P.card) :
    let S := univ.filter (fun j ↦ t j < 1)
    P.card + (C.submatrix (fun j : S ↦ j.val) id).rank < Fintype.card R ∧
      ∑ i ∈ P, w i ≤ ∑ j, β j := by
  classical
  let S := univ.filter (fun j ↦ t j < 1)
  obtain ⟨J,u,N,hJ,hli,hs,hN,hk,hk',hj,hc'⟩ := choose_slice C S
  let A := (L.map χ * C.map (onReal ρ) * N.map (onReal ρ))
  have hA : (A.submatrix (fun i : P ↦ i.val) id).rank = min u P.card :=
    hr u N hN hc' (fun j h k ↦ congrFun (congrFun hk ⟨j,by simp [S,h]⟩) k)
  have hjoint := joint_rank (χ := χ) (ρ := ρ) (L := L) hli hj hk' hA
  have hu : P.card < u := by
    by_contra! h
    obtain ⟨Q,hQ,hQi,hQs⟩ := basis_rows (tests χ ρ L C) (P.disjSum J)
    have hq : Q.card = Fintype.card R := by
      rw [card_rows hQi,hQs,hjoint,min_eq_left h,hj]
    have hn' : ∀ i ∈ Q, 0 < rowWeight w t i := by
      rintro (i|j) hi'
      · exact hpos _ (inl_mem_disjSum.mp (hQ hi'))
      · exact sub_pos.mpr (mem_filter.mp (hJ (inr_mem_disjSum.mp (hQ hi')))).2
    exact no_positive_basis hp hQi hn' hq
  have hi : LinearIndepOn T (tests χ ρ L C) (P.disjSum J) := by
    rw [min_eq_right hu.le, ← Fintype.card_coe P, rank_eq_rows] at hA
    exact mixed_indep (χ := χ) (ρ := ρ) (L := L) (P := P) hli hk' hA
  obtain ⟨V,hV,hleft,hVi,hVc⟩ := by_coordinates hc hi
  obtain ⟨B,hB,hBi,hBc,hW⟩ := mixed_budget hw hc hVi hVc
  rw [hleft] at hW
  have hjt : ∀ j ∈ B, j ∉ V.toRight → t j = 1 := by
    intro j hj hj'
    apply (hb j).2.eq_of_not_lt
    intro ht
    apply hBi.notMem_span hj
    have hJ' : (J : Set D) ⊆ (B : Set D) \ {j} := by
      intro k hk
      have hv := mem_toRight.mpr (hV (inr_mem_disjSum.mpr hk))
      exact ⟨hB hv, fun he ↦ hj' ((show k = j from he) ▸ hv)⟩
    apply span_mono (Set.image_mono hJ')
    rw [hs]
    exact subset_span ⟨j, by simp [S,ht], rfl⟩
  have hsum : (∑ j ∈ V.toRight, (1 - t j)) = ∑ j ∈ B, (1 - t j) :=
    sum_subset hB fun j hj hv ↦ by rw [hjt j hj hv, sub_self]
  rw [hsum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hBc] at hW
  refine ⟨by change _ + (C.submatrix (fun j : S ↦ j.val) id).rank < _; omega, ?_⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun j _ _ ↦ (hb j).1))
  linarith

end OrbitProof
