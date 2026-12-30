module

public import OrbitProof.Algebra.MatrixSpec
public import OrbitProof.Algebra.Specialize

/-! Extending a test plane by the missing numerator axes. -/

public section

namespace OrbitProof

open Matrix

variable {I J S T L K : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype T]
    [DecidableEq I] [DecidableEq S] [DecidableEq T] [Field L] [Field K]

omit [Fintype I] [DecidableEq I] in
theorem append_axes (C : Matrix J S L) (h : LinearIndependent L C.col) :
    LinearIndependent L (fromBlocks C 0 0 (1 : Matrix T T L)).col := by
  obtain ⟨f, hf⟩ := exists_full_col_minor h
  apply indep_of_minor (f := Sum.map f id)
  have eq : (fromBlocks C 0 0 (1 : Matrix T T L)).submatrix (Sum.map f id) id =
      fromBlocks (C.submatrix f id) 0 0 (1 : Matrix T T L) := by
    ext (i|i) (j|j) <;> rfl
  rw [eq, det_fromBlocks_zero₁₂, det_one, mul_one]
  exact hf

omit [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype J] [Fintype T] [DecidableEq T]
  [Fintype I] in
theorem reorder_columns {D : Type} (e : S ≃ I) (d : D ≃ J)
    (C : Matrix D S K) (h : LinearIndependent K C.col) :
    LinearIndependent K (C.submatrix d.symm e.symm).col := by
  let p : (J → K) →ₗ[K] D → K :=
    { toFun := fun x => x ∘ d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearIndependent.of_comp p
  have eq : p ∘ (C.submatrix d.symm e.symm).col = C.col ∘ e.symm := by
    ext i j
    change C (d.symm (d j)) _ = _
    rw [d.symm_apply_apply]
    rfl
  rw [eq]
  exact h.comp _ e.symm.injective

omit [Fintype I] [Fintype J] [Fintype S] [Fintype T] in
theorem split_error (e : S ⊕ T ≃ I) (X : Matrix I J K) :
    (fromCols X (-1)).submatrix e
      ((Equiv.sumAssoc J S T).trans (Equiv.sumCongr (Equiv.refl J) e)) =
      fromBlocks (fromCols (X.submatrix (fun s => e (.inl s)) id) (-1)) 0
        (fromCols (X.submatrix (fun t => e (.inr t)) id) 0) (-1) := by
  ext (s|t) ((j|s')|t') <;> simp [Matrix.one_apply]

theorem test_rows (e : S ⊕ T ≃ I) (X : Matrix I J K) (ρ : L →+* K)
    (h : ∀ C : Matrix (J ⊕ I) I L, LinearIndependent L C.col →
      (fromCols X (-1) * C.map ρ).det ≠ 0)
    (C : Matrix (J ⊕ S) S L) (hC : LinearIndependent L C.col) :
    (fromCols (X.submatrix (fun s => e (.inl s)) id) (-1) * C.map ρ).det ≠ 0 := by
  let d := (Equiv.sumAssoc J S T).trans (Equiv.sumCongr (Equiv.refl J) e)
  let B := fromBlocks C 0 0 (1 : Matrix T T L)
  have hb : LinearIndependent L B.col := append_axes C hC
  have hfull := h _ (reorder_columns e d B hb)
  have h₀ : ((fromCols X (-1)).submatrix e d *
      ((B.submatrix d.symm e.symm).map ρ).submatrix d e).det ≠ 0 := by
    rw [submatrix_mul_equiv, det_submatrix_equiv_self]
    exact hfull
  have he : ((B.submatrix d.symm e.symm).map ρ).submatrix d e =
      fromBlocks (C.map ρ) 0 0 (1 : Matrix T T K) := by
    ext (i|i) (j|j) <;> simp [B, Matrix.one_apply, apply_ite ρ]
  rw [he, show (fromCols X (-1)).submatrix e d = _ from split_error e X,
      fromBlocks_multiply] at h₀
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, det_fromBlocks_zero₁₂] at h₀
  exact left_ne_zero_of_mul h₀

omit [Fintype I] [Fintype J] in
theorem map_error {Ω : IntermediateField k ℂ} (X : Matrix I J (composite Ω)) :
    (errorMatrix X).map (fun a => (a : ℂ)) = fromCols (X.map (fun x => (x : ℂ))) (-1) := by
  ext i (j|j)
  · rfl
  · simp [errorMatrix, Matrix.one_apply, apply_ite Subtype.val]

theorem R0.rows {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}
    (hx : R0 X) (s : Finset I) : R0 (X.submatrix (fun i : s => i.val) id) := by
  intro C hC
  rw [map_error]
  let e : s ⊕ {i // i ∉ s} ≃ I := Equiv.sumCompl (fun i => i ∈ s)
  exact test_rows e (X.map (fun x => (x : ℂ))) orbitClosure.val.toRingHom
    (fun B hb => by have h := hx B hb; rw [map_error] at h; exact h) C hC

end OrbitProof
