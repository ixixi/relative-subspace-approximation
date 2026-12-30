module

public import OrbitProof.Matrix.Rank
public import OrbitProof.Matrix.Mixed

/-!
# Restricting the errors and denominator coordinates to a plane
-/

@[expose] public noncomputable section

namespace OrbitProof.Nearest

open Products Matrix Finset Submodule

variable {I J R F T : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype R] [Field F] [Field T]
  {χ : F →+* T} {ρ : ℂ →+* T} {X : Matrix I J F}
  {C : Matrix (J ⊕ I) R ℝ}

def qSet (J I : Type) [Fintype J] : Finset (J ⊕ I) := univ.disjSum ∅

omit [Fintype R] in
theorem error_entry (χ : F →+* T) (ρ : ℂ →+* T) (X : Matrix I J F)
    (C : Matrix (J ⊕ I) R ℝ) (i : I) (r : R) :
    ((fromCols X (-1 : Matrix I I F)).map χ * C.map (onReal ρ)) i r =
      (∑ j, χ (X i j) * onReal ρ (C (.inl j) r)) - onReal ρ (C (.inr i) r) := by
  simp [mul_apply, Fintype.sum_sum_type, one_apply, apply_ite χ, sub_eq_add_neg]

omit [Fintype R] in
/-- A nonzero projection onto the denominator block rules out a zero
restricted error row, by the rank condition for that single row. -/
theorem row_nonzero (hX : AllRanks χ ρ X) {j : J} {r : R} (hn : C (.inl j) r ≠ 0)
    (i : I) : ((fromCols X (-1 : Matrix I I F)).map χ * C.map (onReal ρ)).row i ≠ 0 := by
  classical
  let s : Finset I := {i}
  let Y := X.submatrix (fun u : s => u.val) id
  let B : Matrix (J ⊕ ↥s) Unit ℝ :=
    Matrix.of fun d _ => C (Sum.map id Subtype.val d) r
  have hi : LinearIndependent ℝ B.col :=
    LinearIndependent.of_subsingleton () (fun h => hn (congrFun h (.inl j)))
  have hr := hX.2 s B hi
  intro hz
  have he : (fromCols Y (-1 : Matrix s s F)).map χ * B.map (onReal ρ) = 0 := by
    ext u v
    have hu : u.val = i := mem_singleton.mp u.property
    have ha : ((fromCols X (-1 : Matrix I I F)).map χ * C.map (onReal ρ)) i r = 0 := congrFun hz r
    rw [error_entry] at ha
    rw [error_entry]
    simpa [Y, B, hu] using ha
  change ((fromCols Y (-1 : Matrix s s F)).map χ * B.map (onReal ρ)).rank = _ at hr
  rw [he, rank_zero] at hr
  simp [s] at hr

/-- A numerator coordinate is a linear combination of the corresponding
error and denominator coordinates. Thus the latter tests already span. -/
theorem error_q_span (χ : F →+* T) (ρ : ℂ →+* T) (X : Matrix I J F)
    (hc : LinearIndependent ℝ C.col) :
    span T (tests χ ρ (fromCols X (-1 : Matrix I I F)) C ''
      (↑((univ : Finset I).disjSum (qSet J I)) : Set (I ⊕ (J ⊕ I)))) = ⊤ := by
  let v := tests χ ρ (fromCols X (-1 : Matrix I I F)) C
  let s := (↑((univ : Finset I).disjSum (qSet J I)) : Set (I ⊕ (J ⊕ I)))
  let W := span T (v '' s)
  have hq (j : J) : v (.inr (.inl j)) ∈ W :=
    subset_span ⟨_, by simp [s, qSet], rfl⟩
  have he (i : I) : v (.inl i) ∈ W := subset_span ⟨_, by simp [s], rfl⟩
  apply top_unique
  rw [← full_span (col_map (onReal ρ) hc)]
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  cases j with
  | inl j => exact hq j
  | inr i =>
    have eq : (C.map (onReal ρ)).row (.inr i) =
        (∑ j : J, χ (X i j) • v (.inr (.inl j))) - v (.inl i) := by
      ext r
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change onReal ρ (C (.inr i) r) = _ -
        ((fromCols X (-1 : Matrix I I F)).map χ * C.map (onReal ρ)) i r
      rw [error_entry]
      exact (sub_sub_cancel (∑ j, χ (X i j) * onReal ρ (C (.inl j) r)) _).symm
    rw [eq]
    exact W.sub_mem (W.sum_mem (fun j _ => W.smul_mem _ (hq j))) (he i)

end OrbitProof.Nearest
