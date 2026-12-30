module

public import OrbitProof.Filtration.Chart
public import OrbitProof.Estimates.WeightSpec

/-! Selecting and completing restricted row systems. -/

@[expose] public noncomputable section

namespace OrbitProof.Products

open Matrix Module Submodule Finset

variable {D I R J F T U : Type} [Fintype D] [Fintype I] [Fintype R] [Fintype J]
  [Fintype U] [Field F] [Field T]

omit [Fintype R] in
theorem extend_rows (v : I → R → T) (s t : Finset I)
    (hi : LinearIndepOn T v s) (hst : s ⊆ t) :
    ∃ u : Finset I, s ⊆ u ∧ u ⊆ t ∧ LinearIndepOn T v u ∧
      span T (v '' (u : Set I)) = span T (v '' (t : Set I)) := by
  classical
  have hs : (s : Set I) ⊆ t := hst
  refine ⟨(hi.extend hs).toFinset, ?_⟩
  simp only [← coe_subset, Set.coe_toFinset]
  exact ⟨hi.subset_extend hs, hi.extend_subset hs, hi.linearIndepOn_extend hs,
    hi.span_image_extend_eq_span_image hs⟩

omit [Fintype R] in
theorem basis_rows (v : I → R → T) (s : Finset I) :
    ∃ u : Finset I, u ⊆ s ∧ LinearIndepOn T v u ∧
      span T (v '' (u : Set I)) = span T (v '' (s : Set I)) := by
  obtain ⟨u,-,hu,hi,h⟩ := extend_rows v ∅ s (by simp) (empty_subset s)
  exact ⟨u,hu,hi,h⟩

omit [Fintype R] [Fintype I] in
theorem card_rows {v : I → R → T} {s : Finset I} (h : LinearIndepOn T v s) :
    s.card = finrank T (span T (v '' (s : Set I))) := by
  rw [Set.image_eq_range, finrank_span_eq_card h.linearIndependent]
  exact (Fintype.card_coe _).symm

omit [Fintype I] in
theorem card_basis {v : I → R → T} {s : Finset I} (h : LinearIndepOn T v s)
    (hs : span T (v '' (s : Set I)) = ⊤) : s.card = Fintype.card R := by
  rw [card_rows h, hs, finrank_top, finrank_pi]

theorem rank_eq_rows (A : Matrix I R T) :
    A.rank = Fintype.card I ↔ LinearIndependent T A.row := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

omit [Fintype I] in
theorem rank_eq_cols (A : Matrix I R T) :
    A.rank = Fintype.card R ↔ LinearIndependent T A.col := by
  rw [rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span]
  exact eq_comm

theorem full_span {A : Matrix D R T} (h : LinearIndependent T A.col) :
    span T (Set.range A.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← rank_eq_finrank_span_row, (rank_eq_cols A).mpr h, finrank_pi]

theorem row_map (e : F →+* T) {A : Matrix I R F} (h : LinearIndependent F A.row) :
    LinearIndependent T (A.map e).row := by
  classical
  obtain ⟨f,hf⟩ := exists_full_minor h
  have hi : LinearIndependent T ((A.map e).submatrix id f).row := by
    apply linearIndependent_rows_of_det_ne_zero
    exact ((e.map_det (A.submatrix id f)) ▸ (map_ne_zero e).mpr hf)
  let l : (R → T) →ₗ[T] (I → T) :=
    { toFun := fun v ↦ v ∘ f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp l hi

theorem col_map (e : F →+* T) {A : Matrix I R F} (h : LinearIndependent F A.col) :
    LinearIndependent T (A.map e).col := row_map e (A := Aᵀ) h

omit [Fintype U] in
theorem joint_independent {A : Matrix I R T} {V : Matrix J R T} {N : Matrix R U T}
    (hV : LinearIndependent T V.row) (hVN : V * N = 0)
    (hA : LinearIndependent T (A * N).row) :
    LinearIndependent T (Sum.elim A.row V.row) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fintype.sum_sum_type] at hc
  have eq : ∑ i, c (.inl i) • (A * N).row i = 0 := by
    have h := congrArg N.vecMulLinear hc
    rw [map_add, map_sum, map_sum, map_zero] at h
    have he (j) : N.vecMulLinear (V.row j) = 0 := by
      change (V*N).row j = 0
      rw [hVN]; rfl
    simp only [map_smul, Sum.elim_inl, Sum.elim_inr, he, smul_zero,
      Finset.sum_const_zero, add_zero] at h
    exact h
  have h₁ := Fintype.linearIndependent_iff.mp hA _ eq
  simp only [h₁, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr] at hc
  cases i with
  | inl i => exact h₁ i
  | inr i => exact Fintype.linearIndependent_iff.mp hV _ hc i

omit [Fintype I] in
theorem slice (A : Matrix I R F) :
    ∃ (u : ℕ) (N : Matrix R (Fin u) F), LinearIndependent F N.col ∧ A * N = 0 ∧
      A.rank + u = Fintype.card R := by
  let S := LinearMap.ker A.mulVecLin
  let b := Module.finBasis F S
  let N := Matrix.of fun i j ↦ (b j).val i
  refine ⟨finrank F S, N, ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  · exact Matrix.ext fun i j ↦ congrFun (show A *ᵥ (b j).val = 0 from (b j).property) i
  · simpa only [rank, finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

abbrev onReal (ρ : ℂ →+* T) := ρ.comp Complex.ofRealHom

variable [DecidableEq D]
def tests (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F) (C : Matrix D R ℝ) :
    I ⊕ D → R → T :=
  Sum.elim (L.map χ * C.map (onReal ρ)).row (C.map (onReal ρ)).row

variable {χ : F →+* T} {ρ : ℂ →+* T} {L : Matrix I D F} {C : Matrix D R ℝ}

omit [Fintype I] [Fintype R] in
theorem tests_mixed :
    tests χ ρ L C = ((mixedRows L).map χ * C.map (onReal ρ)).row := by
  funext i r
  cases i with
  | inl i => rfl
  | inr j =>
    change ρ (C j r : ℂ) = _
    simp [Matrix.row, Matrix.mul_apply, mixedRows, one_apply, apply_ite χ]

omit [Fintype I] [DecidableEq D] in
theorem tests_full (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (hc : LinearIndependent ℝ C.col) :
    span T (Set.range (tests χ ρ L C)) = ⊤ := by
  apply top_unique
  rw [← full_span (col_map (onReal ρ) hc)]
  exact span_mono fun _ ⟨j,hj⟩ ↦ ⟨.inr j,hj⟩

variable [DecidableEq R]

omit [Fintype I] in
theorem tests_det (f : R ↪ I ⊕ D) :
    (restrictedRows χ ρ L C f).det ≠ 0 ↔ LinearIndependent T (tests χ ρ L C ∘ f) := by
  rw [tests_mixed, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_row_iff_isUnit]
  have eq : restrictedRows χ ρ L C f =
      ((mixedRows L).map χ * C.map (onReal ρ)).submatrix f id := by
    rw [submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  rw [eq]; rfl

omit [Fintype I] in
omit [DecidableEq R] in
theorem family_of_set {s : Finset I} {v : I → R → T} (h : LinearIndepOn T v s)
    (hc : s.card = Fintype.card R) :
    ∃ f : R ↪ I, LinearIndependent T (v ∘ f) ∧ (∀ r, f r ∈ s) ∧
      ∀ g : I → ℝ, (∑ r, g (f r)) = ∑ i ∈ s, g i := by
  let e : R ≃ s := Fintype.equivOfCardEq (hc.symm.trans (Fintype.card_coe s).symm)
  refine ⟨⟨fun i ↦ e i, Subtype.val_injective.comp e.injective⟩,
    h.linearIndependent.comp e e.injective, fun r ↦ (e r).property, fun g ↦ ?_⟩
  exact (e.sum_comp fun x : s ↦ g x).trans (Finset.sum_attach s g)

end OrbitProof.Products
