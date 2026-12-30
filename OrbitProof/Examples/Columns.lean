module

public import OrbitProof.Examples.Wronskian
public import OrbitProof.Examples.Remainder

/-! A shear in the coefficient space accounts for all matrix shifts.
The low-degree coefficients have the sign of the numerator block. -/

@[expose] public noncomputable section

namespace OrbitProof.Wr

open Matrix Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {I : Type} [Fintype I] {n m : ℕ}

def shiftedBasis (U : Matrix (Fin n) (Fin m) K) : Fin m ⊕ Fin n → K[X] :=
  Sum.elim
    (fun j => X ^ (n+j.val) + ∑ i, U i j • X ^ i.val)
    (fun i => -X ^ i.val)

theorem shiftedBasis_independent (U : Matrix (Fin n) (Fin m) K) :
    LinearIndependent K (shiftedBasis U) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a h
  rw [Fintype.sum_sum_type] at h
  simp only [shiftedBasis, Sum.elim_inl, Sum.elim_inr] at h
  have hq (j : Fin m) : a (.inl j) = 0 := by
    have hz := congrArg (fun p : K[X] => p.coeff (n+j.val)) h
    have hne (i : Fin n) : n+j.val ≠ i.val := by omega
    simpa [coeff_X_pow, hne, Fin.val_inj, eq_comm (a := j)] using hz
  simp only [hq, zero_smul, Finset.sum_const_zero, zero_add] at h
  rintro (j|i)
  · exact hq j
  have hz := congrArg (fun p : K[X] => p.coeff i.val) h
  simpa [coeff_X_pow, Fin.val_inj] using hz

def combine (P : I → K[X]) (A : Matrix I (Fin n) K) (j : Fin n) : K[X] :=
  ∑ i, A i j • P i

theorem combine_independent {P : I → K[X]} {A : Matrix I (Fin n) K}
    (hp : LinearIndependent K P) (hA : LinearIndependent K A.col) :
    LinearIndependent K (combine P A) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h
  have h0 : ∑ i, (∑ j, a j * A i j) • P i = 0 := by
    simpa only [combine, Finset.smul_sum, smul_smul, Finset.sum_smul, Finset.sum_comm
      (γ := Fin n)] using h
  have he := Fintype.linearIndependent_iff.mp hp _ h0
  apply Fintype.linearIndependent_iff.mp hA
  ext i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
    using he i

def jetsAt (n : ℕ) (x : L) (P : I → K[X]) : Matrix (Fin n) I L :=
  Matrix.of fun i j => aeval x (hasseDeriv i.val (P j))

theorem jetsAt_monomial (x : L) (i r : ℕ) :
    aeval x (hasseDeriv i (X ^ r : K[X])) = (taylor x (X ^ r)).coeff i := by
  rw [taylor_coeff, aeval_def, eval₂_eq_eval_map, ← hasseDeriv_map]
  simp

theorem jetsAt_combine (x : L) (P : I → K[X]) (A : Matrix I (Fin n) K) :
    (jets (combine P A)).map (aeval x) = jetsAt n x P * A.map (algebraMap K L) := by
  ext i j
  simp only [jets, jetsAt, combine, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    map_sum, map_smul]
  simp only [Algebra.smul_def]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem jetsAt_shiftedBasis (x : L) (U : Matrix (Fin n) (Fin m) K) :
    jetsAt n x (shiftedBasis U) =
      translate n x * Matrix.fromCols (remainderMatrix n m x + U.map (algebraMap K L)) (-1) := by
  rw [Matrix.mul_fromCols, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one]
  ext i j
  cases j with
  | inl j =>
    simp only [jetsAt, shiftedBasis, Matrix.of_apply, Sum.elim_inl, map_add, map_sum, map_smul,
      jetsAt_monomial, Matrix.fromCols_apply_inl, Matrix.add_apply,
      translate_remainder]
    simp only [Algebra.smul_def]
    rw [Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  | inr j =>
    simp only [jetsAt, shiftedBasis, Matrix.of_apply, Sum.elim_inr, map_neg, jetsAt_monomial,
      Matrix.fromCols_apply_inr, Matrix.neg_apply, translate]

theorem shifted_det [CharZero K] {x : L} (hx : Transcendental K x)
    (U : Matrix (Fin n) (Fin m) K)
    (A : Matrix (Fin m ⊕ Fin n) (Fin n) K) (hA : LinearIndependent K A.col) :
    (Matrix.fromCols (remainderMatrix n m x + U.map (algebraMap K L)) (-1) *
      A.map (algebraMap K L)).det ≠ 0 := by
  have h := jets_eval_det (combine_independent (shiftedBasis_independent U) hA) hx
  rw [jetsAt_combine, jetsAt_shiftedBasis, Matrix.mul_assoc, Matrix.det_mul] at h
  exact (mul_ne_zero_iff.mp h).2

end OrbitProof.Wr
