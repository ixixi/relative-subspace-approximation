module

public import OrbitProof.Examples.Columns
public import OrbitProof.Algebra.MatrixSpec

/-! The determinant condition for the shifted remainder matrices and
its one-row specialization. -/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Wr

variable {Ω : IntermediateField k ℂ} {n m : ℕ}

def shiftedRemainder (x : composite Ω) (U : Matrix (Fin n) (Fin m) orbitField) :
    Matrix (Fin n) (Fin m) (composite Ω) :=
  remainderMatrix n m x + U.map (algebraMap orbitField (composite Ω))

theorem shiftedRemainder_R0 (x : composite Ω) (hx : Transcendental orbitClosure (x : ℂ))
    (U : Matrix (Fin n) (Fin m) orbitField) : R0 (shiftedRemainder x U) := by
  let V := U.map (algebraMap orbitField orbitClosure)
  have he :
      (errorMatrix (shiftedRemainder x U)).map (fun t => (t : ℂ)) =
        Matrix.fromCols (remainderMatrix n m (x : ℂ) + V.map (algebraMap orbitClosure ℂ)) (-1) := by
    ext i j
    cases j with
    | inl j =>
      simp only [errorMatrix, shiftedRemainder, Matrix.map_apply, Matrix.fromCols_apply_inl,
        Matrix.add_apply]
      have hr := congrArg (fun M => M i j)
        (remainder_map (algebraMap (composite Ω) ℂ) x n m)
      change ((remainderMatrix n m x i j : composite Ω) : ℂ) = remainderMatrix n m (x : ℂ) i j at hr
      rw [IntermediateField.coe_add, hr]
      rfl
    | inr j =>
      simp only [errorMatrix, Matrix.map_apply, Matrix.fromCols_apply_inr,
        Matrix.neg_apply, Matrix.one_apply, IntermediateField.coe_neg]
      split <;> simp
  intro A hA
  rw [he]
  exact shifted_det hx V A hA

theorem remainder_R0 (x : composite Ω) (hx : Transcendental orbitClosure (x : ℂ)) (n m : ℕ) :
    R0 (remainderMatrix n m x) := by
  have h := shiftedRemainder_R0 x hx (0 : Matrix (Fin n) (Fin m) orbitField)
  have hz : (0 : Matrix (Fin n) (Fin m) orbitField).map
      (algebraMap orbitField (composite Ω)) = 0 := by ext; simp
  rwa [shiftedRemainder, hz, add_zero] at h

theorem powerRow {K : Type*} [Field K] (x : K) (i : Fin 1) (j : Fin m) :
    remainderMatrix 1 m x i j = x ^ (j.val + 1) := by
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi, remainderMatrix, Nat.add_comm 1]

theorem powerRow_R0 (x : composite Ω) (hx : Transcendental orbitClosure (x : ℂ)) (m : ℕ) :
    R0 (Matrix.of (fun (_ : Fin 1) (j : Fin m) => x ^ (j.val + 1))) := by
  convert remainder_R0 x hx 1 m using 1
  ext i j
  exact congrArg Subtype.val (powerRow x i j).symm

theorem two_by_two {K : Type*} [Field K] (x : K) :
    remainderMatrix 2 2 x = !![-x^2, -2*x^3; 2*x, 3*x^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [remainderMatrix, Finset.sum_range_succ, Nat.choose] <;> ring

theorem two_by_two_relation {K : Type*} [Field K] (x : K) :
    3 * remainderMatrix 2 2 x 0 0 + remainderMatrix 2 2 x 1 1 = 0 := by
  rw [two_by_two]
  simp

end OrbitProof
