module

public import OrbitProof.Filtration.Plateau

/-! A normalized chart of a common kernel, expressed by complementary minors. -/

@[expose] public noncomputable section

namespace OrbitProof

open Module Submodule Matrix

variable {D R I M : Type} [Fintype D] [Fintype I] [Fintype R]
    [DecidableEq I] [DecidableEq R] [Field M]

theorem exists_full_minor {W : Matrix I D M} (hw : LinearIndependent M W.row) :
    ∃ f : I → D, (W.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨s,hs,hs',hi⟩ := exists_linearIndependent M (Set.range W.col)
  let : Finite s := hi.finite
  let : Fintype s := Fintype.ofFinite _
  have e : Fintype.card s = Fintype.card I := by
    rw [← hw.rank_matrix, rank_eq_finrank_span_cols, ← hs', ← finrank_span_eq_card hi,
      show Set.range (Subtype.val : s → I → M) = s by ext; simp]
  let b := Fintype.equivOfCardEq e.symm
  choose f hf using fun i ↦ hs (b i).property
  refine ⟨f, ?_⟩
  have eq : (W.submatrix id f).col = fun i ↦ (b i).val := funext hf
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit, eq]
  exact hi.comp b b.injective

omit [Fintype D] in
theorem minor_injective {W : Matrix I D M} {f : I → D}
    (hf : (W.submatrix id f).det ≠ 0) : Function.Injective f := by
  intro i j h
  by_contra hij
  exact hf (det_zero_of_column_eq hij (by simp [h]))

/-- The free coordinates come first. -/
abbrev freeRows (e : R ⊕ I ≃ D) : R → D := fun r ↦ e (.inl r)
abbrev depRows (e : R ⊕ I ≃ D) : I → D := fun i ↦ e (.inr i)

omit [DecidableEq I] [DecidableEq R] in
theorem complete_minor {f : I → D} (hf : Function.Injective f)
    (hc : Fintype.card R + Fintype.card I = Fintype.card D) :
    ∃ e : R ⊕ I ≃ D, depRows e = f := by
  classical
  let s := Set.range f
  let b : s ⊕ (sᶜ : Set D) ≃ D := Equiv.Set.sumCompl s
  let c : I ≃ s := Equiv.ofInjective f hf
  have he : Fintype.card R = Fintype.card (sᶜ : Set D) := by
    have hm := Fintype.card_congr b
    rw [Fintype.card_sum, ← Fintype.card_congr c] at hm
    omega
  let r := Fintype.equivOfCardEq he
  exact ⟨((Equiv.sumCongr r c).trans (Equiv.sumComm _ _)).trans b, rfl⟩

variable (W : Matrix I D M) (e : R ⊕ I ≃ D)

abbrev pivotMinor := W.submatrix id (depRows e)

omit [DecidableEq I] [DecidableEq R] in
theorem split_mulVec (x : D → M) :
    W *ᵥ x = W.submatrix id (freeRows e) *ᵥ (x ∘ freeRows e) +
      pivotMinor W e *ᵥ (x ∘ depRows e) := by
  ext i
  simp only [mulVec_apply_eq_sum, Pi.add_apply, ← e.sum_comp (fun j ↦ W i j * x j),
    Fintype.sum_sum_type]
  rfl

/-- Identity on the free rows, and the negatives of Cramer ratios elsewhere. -/
def kernelChart : Matrix D R M :=
  Matrix.of fun j k ↦ Sum.elim
    (fun r ↦ (1 : Matrix R R M) r k)
    (fun i ↦ -((pivotMinor W e).det⁻¹ * (pivotMinor W e).cramer (W.col (freeRows e k)) i))
    (e.symm j)

omit [Fintype D] [Fintype R] in
theorem kernelChart_free (j k : R) :
    kernelChart W e (freeRows e j) k = (1 : Matrix R R M) j k := by
  simp [kernelChart, freeRows]

omit [Fintype D] [Fintype R] in
theorem kernelChart_id : (kernelChart W e).submatrix (freeRows e) id = 1 :=
  Matrix.ext (kernelChart_free W e)

omit [Fintype D] [Fintype R] in
theorem kernelChart_dep (j : I) (k : R) :
    kernelChart W e (depRows e j) k =
      -((pivotMinor W e).det⁻¹ * (pivotMinor W e).cramer (W.col (freeRows e k)) j) := by
  simp [kernelChart, depRows]

theorem kernelChart_eq (h : (pivotMinor W e).det ≠ 0) (k : R) :
    W *ᵥ (kernelChart W e).col k = 0 := by
  have h₁ : (kernelChart W e).col k ∘ freeRows e = Pi.single k 1 := by
    ext i
    simp [Matrix.col, kernelChart_free, Matrix.one_apply, Pi.single_apply]
  have h₂ : (kernelChart W e).col k ∘ depRows e =
      -((pivotMinor W e).det⁻¹ • (pivotMinor W e).cramer (W.col (freeRows e k))) :=
    funext (fun j ↦ kernelChart_dep W e j k)
  rw [split_mulVec W e, h₁, h₂, mulVec_single_one, mulVec_neg, mulVec_smul, mulVec_cramer,
    inv_smul_smul₀ h]
  exact add_neg_cancel _

omit [DecidableEq R] in
theorem kernelChart_unique (h : (pivotMinor W e).det ≠ 0)
    {x y : D → M} (hx : W *ᵥ x = 0) (hy : W *ᵥ y = 0)
    (hxy : x ∘ freeRows e = y ∘ freeRows e) : x = y := by
  have he : x ∘ depRows e = y ∘ depRows e := by
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [split_mulVec W e, hxy] at hx
    rw [split_mulVec W e] at hy
    exact add_left_cancel (hx.trans hy.symm)
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact congrFun hxy j
  | inr j => exact congrFun he j

theorem kernelChart_mul (h : (pivotMinor W e).det ≠ 0) :
    W * kernelChart W e = 0 := by
  ext i j
  exact congrFun (kernelChart_eq W e h j) i

theorem kernelChart_reconstruct (h : (pivotMinor W e).det ≠ 0)
    {x : D → M} (hx : W *ᵥ x = 0) :
    kernelChart W e *ᵥ (x ∘ freeRows e) = x := by
  apply kernelChart_unique W e h _ hx
  · change (kernelChart W e).submatrix (freeRows e) id *ᵥ (x ∘ freeRows e) = _
    rw [kernelChart_id, one_mulVec]
  · rw [mulVec_mulVec, kernelChart_mul W e h, zero_mulVec]

theorem kernelChart_rank (h : (pivotMinor W e).det ≠ 0) :
    LinearMap.range (kernelChart W e).mulVecLin = commonKernel (span M (Set.range W.row)) ∧
    finrank M (commonKernel (span M (Set.range W.row))) = Fintype.card R := by
  have hr : LinearMap.range (kernelChart W e).mulVecLin =
      commonKernel (span M (Set.range W.row)) := by
    ext x
    rw [commonKernel_matrix]
    constructor
    · rintro ⟨v,rfl⟩
      rw [mulVecLin_apply, mulVec_mulVec, kernelChart_mul W e h, zero_mulVec]
    · exact fun hx ↦ ⟨_,kernelChart_reconstruct W e h hx⟩
  refine ⟨hr, ?_⟩
  have hi : Function.Injective (kernelChart W e).mulVecLin := by
    intro x y he
    have h' : (kernelChart W e).submatrix (freeRows e) id *ᵥ x =
        (kernelChart W e).submatrix (freeRows e) id *ᵥ y :=
      congrArg (fun z ↦ z ∘ freeRows e) he
    simpa [kernelChart_id] using h'
  rw [← hr, LinearMap.finrank_range_of_inj hi, finrank_pi]

theorem kernelChart_zero [DecidableEq D] (h : (pivotMinor W e).det ≠ 0)
    (j : D) (hz : Pi.single j (1 : M) ∈ span M (Set.range W.row)) (k : R) :
    kernelChart W e j k = 0 := by
  have hz' := (commonKernel_matrix W).mpr (kernelChart_eq W e h k) _ hz
  simpa using hz'

end OrbitProof
