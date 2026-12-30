module

public import OrbitProof.Algebra.Domain
public import OrbitProof.Filtration.Chart

/-! Specialization preserving full column rank, including the empty minor. -/

public section

namespace OrbitProof

open Matrix

variable {K F I D : Type} [Field K] [Field F] [Fintype I] [DecidableEq I] [Fintype D]

omit [Fintype D] in
theorem indep_of_minor {C : Matrix D I K} {f : I → D} (h : (C.submatrix f id).det ≠ 0) :
    LinearIndependent K C.col := by
  let p : (D → K) →ₗ[K] I → K :=
    { toFun := fun x => x ∘ f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp p (linearIndependent_cols_of_det_ne_zero h)

theorem exists_full_col_minor {C : Matrix D I K} (h : LinearIndependent K C.col) :
    ∃ f : I → D, (C.submatrix f id).det ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_full_minor (W := C.transpose) h
  refine ⟨f, ?_⟩
  rw [← det_transpose]
  exact hf

omit [DecidableEq I] in
theorem specialize_matrix (K : Type) [Field K] [IsAlgClosed K] [Algebra K F]
    (C : Matrix D I F) (h : LinearIndependent F C.col) :
    ∃ (A : Subalgebra K F) (C' : Matrix D I A) (σ : A →ₐ[K] K),
      C'.map A.val = C ∧ LinearIndependent K (C'.map σ).col := by
  classical
  let S := Set.range (fun j : D × I => C j.1 j.2)
  let A := Algebra.adjoin K S
  have : Algebra.FiniteType K A :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  let C' : Matrix D I A := Matrix.of fun j i =>
    ⟨C j i, Algebra.subset_adjoin (show C j i ∈ S from ⟨(j,i), rfl⟩)⟩
  obtain ⟨f, hf⟩ := exists_full_col_minor h
  have hne : (C'.submatrix f id).det ≠ 0 := by
    intro he
    have e := congrArg A.val.toRingHom he
    rw [RingHom.map_det, map_zero] at e
    exact hf e
  obtain ⟨σ, hσ⟩ := specialize_ne_zero K hne
  refine ⟨A, C', σ, rfl, indep_of_minor (f := f) ?_⟩
  change σ.toRingHom (C'.submatrix f id).det ≠ 0 at hσ
  rw [RingHom.map_det] at hσ
  exact hσ

end OrbitProof
