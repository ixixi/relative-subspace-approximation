module

public import OrbitProof.Matrix.Bases

/-! Simultaneous accounting with a mixed basis and a coordinate basis. -/

@[expose] public noncomputable section

namespace OrbitProof.Products

open Matrix Module Submodule Finset

variable {D I R F T U : Type} [Fintype D] [Fintype I] [Fintype R]
  [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {L : Matrix I D F}
  {C : Matrix D R ℝ} {w : I → ℝ} {t β : D → ℝ}

omit [Fintype R] in
theorem row_back (e : F →+* T) {A : Matrix I R F}
    (h : LinearIndependent T (A.map e).row) : LinearIndependent F A.row := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  apply e.injective
  rw [map_zero]
  refine h (e ∘ g) ?_ i
  ext j
  simpa [Finset.sum_apply, row] using congrArg e (congrFun hg j)

omit [Fintype I] in
theorem mixed_indep {P : Finset I} {J : Finset D} {N : Matrix R U ℝ}
    (hv : LinearIndepOn ℝ C.row J)
    (hk : C.submatrix (fun j : J ↦ j.val) id * N = 0)
    (h : LinearIndepOn T ((L.map χ * C.map (onReal ρ)) * N.map (onReal ρ)).row P) :
    LinearIndepOn T (tests χ ρ L C) (P.disjSum J) := by
  let f : (↥P ⊕ ↥J) → I ⊕ D := Sum.map Subtype.val Subtype.val
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h <;> simp [f] at h ⊢ <;> exact h
  have he : (P.disjSum J : Set (I ⊕ D)) = Set.range f := by
    ext x
    cases x <;> simp [f, Set.mem_range, Sum.exists]
  rw [he, linearIndepOn_range_iff hf]
  let A := (L.map χ * C.map (onReal ρ)).submatrix (fun i : P ↦ i.val) id
  let V := C.submatrix (fun j : J ↦ j.val) id
  have hi : LinearIndependent T (V.map (onReal ρ)).row :=
    row_map (onReal ρ) hv.linearIndependent
  have hz : V.map (onReal ρ) * N.map (onReal ρ) = 0 := by
    rw [← Matrix.map_mul, show V * N = 0 from hk]
    ext; simp
  rw [show tests χ ρ L C ∘ f = Sum.elim A.row (V.map (onReal ρ)).row by
    funext x; cases x <;> rfl]
  exact joint_independent (A := A) hi hz h.linearIndependent

variable [DecidableEq D] [DecidableEq R]

omit [Fintype I] in
theorem mixed_budget (hw : WeightInequality χ ρ L w t β C)
    (hc : LinearIndependent ℝ C.col)
    {P : Finset (I ⊕ D)} (hp : LinearIndepOn T (tests χ ρ L C) P)
    (hp' : P.card = Fintype.card R) :
    ∃ B : Finset D, P.toRight ⊆ B ∧ LinearIndepOn ℝ C.row B ∧ B.card = Fintype.card R ∧
      (∑ i ∈ P.toLeft, w i) + (∑ j ∈ P.toRight, (1-t j)) + ∑ j ∈ B, (t j-β j) ≤
        (Fintype.card R : ℝ) := by
  classical
  obtain ⟨f,hf,-,hfe⟩ := family_of_set hp hp'
  have hr : LinearIndepOn ℝ C.row P.toRight := by
    let V := C.submatrix (fun j : P.toRight ↦ j.val) id
    apply row_back (onReal ρ) (A := V)
    let g (j : ↥P.toRight) : ↥P := ⟨Sum.inr j.val, mem_toRight.mp j.property⟩
    have hg : Function.Injective g := fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    exact hp.linearIndependent.comp g hg
  obtain ⟨B,hB,-,hBi,hBs⟩ := extend_rows C.row P.toRight univ hr (subset_univ _)
  rw [coe_univ, Set.image_univ, full_span hc] at hBs
  have hcard := card_basis hBi hBs
  obtain ⟨b,hb,-,hbe⟩ := family_of_set hBi hcard
  refine ⟨B,hB,hBi,hcard,?_⟩
  have hd : (C.submatrix b id).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
    exact hb
  have h := hw f ((tests_det _).mpr hf) b hd
  rw [hfe, hbe (fun j ↦ t j - β j), sum_sum_eq_sum_toLeft_add_sum_toRight] at h
  exact h

omit [Fintype I] in
theorem no_positive_basis (hp : PositiveRankLoss χ ρ L w t C)
    {P : Finset (I ⊕ D)} (hi : LinearIndepOn T (tests χ ρ L C) P)
    (h : ∀ i ∈ P, 0 < rowWeight w t i) : P.card ≠ Fintype.card R := by
  intro hc
  obtain ⟨f,hf,he,-⟩ := family_of_set hi hc
  obtain ⟨r,hr⟩ := hp f ((tests_det f).mpr hf)
  exact hr.not_gt (h _ (he r))

end OrbitProof.Products
