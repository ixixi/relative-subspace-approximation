module

public import OrbitProof.Examples.Columns

/-! The numerical remainder projection and equality of its determinant with
the normalized Wronskian determinant. -/

@[expose] public noncomputable section

namespace OrbitProof.Wr

open Matrix Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n m : ℕ}

theorem remainder_action (x : K) (q : Fin m → K) (p : Fin n → K) (i : Fin n) :
    (∑ j, remainderMatrix n m x i j * q j) - p i =
      (((∑ j, q j • (X ^ (n+j.val) : K[X])) - ∑ j, p j • X ^ j.val) %ₘ
        (X - C x) ^ n).coeff i.val := by
  let M := modByMonicHom ((X - C x) ^ n)
  have hl (j : Fin n) : M (X ^ j.val) = X ^ j.val := by
    apply (modByMonic_eq_self_iff ((monic_X_sub_C x).pow n)).mpr
    simp [degree_pow]
  change _ = (M _).coeff _
  rw [map_sub, map_sum, map_sum, coeff_sub, finsetSum_coeff, finsetSum_coeff]
  simp only [map_smul, hl, coeff_smul, smul_eq_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Fin.val_inj]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [remainder_eq, mul_comm]; rfl)

theorem det_translate (x : L) (n : ℕ) : (translate n x).det = 1 := by
  have h : (translate n x).IsUpperTriangular := by
    intro i j hij
    simp [translate, taylor_pow, taylor_X, coeff_X_add_C_pow,
      Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)]
  rw [det_of_isUpperTriangular h]
  simp [translate, taylor_pow, taylor_X, coeff_X_add_C_pow]

theorem translate_mod (x : L) (P : L[X]) (i : Fin n) :
    ∑ r, translate n x i r * (P %ₘ (X - C x) ^ n).coeff r.val = (taylor x P).coeff i.val := by
  let Q := P %ₘ (X - C x) ^ n
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hd : ((X - C x) ^ n).natDegree = n := by simp [natDegree_pow]
  have h1 : (X - C x) ^ n ≠ 1 := fun h => by rw [h, natDegree_one] at hd; omega
  have hQ : Q.natDegree < n :=
    (natDegree_modByMonic_lt _ ((monic_X_sub_C x).pow n) h1).trans_eq hd
  have he := congrArg (taylor x) (Q.as_sum_range_C_mul_X_pow' hQ)
  rw [map_sum] at he
  have ht : (taylor x Q).coeff i.val = (taylor x P).coeff i.val := by
    obtain ⟨R,hR⟩ := dvd_modByMonic_sub P ((X-C x)^n)
    have h := congrArg (taylor x) hR
    rw [map_sub, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right] at h
    exact sub_eq_zero.mp (by
      rw [← coeff_sub]
      exact X_pow_dvd_iff.mp (show X ^ n ∣ taylor x Q - taylor x P from ⟨_,h⟩) i.val i.isLt)
  rw [← ht, he, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl

theorem remainder_determinant (x : L) (P : Fin n → K[X]) :
    ((jets P).map (aeval x)).det =
      (Matrix.of fun (i j : Fin n) =>
        ((P j).map (algebraMap K L) %ₘ (X - C x) ^ n).coeff i.val).det := by
  let A := Matrix.of fun (i j : Fin n) =>
    ((P j).map (algebraMap K L) %ₘ (X - C x) ^ n).coeff i.val
  have h : (jets P).map (aeval x) = translate n x * A := by
    ext i j
    rw [Matrix.mul_apply, show (∑ r, translate n x i r * A r j) = _ from
      translate_mod x ((P j).map (algebraMap K L)) i, taylor_coeff,
      Matrix.map_apply, jets, Matrix.of_apply, aeval_def, eval₂_eq_eval_map, hasseDeriv_map]
  rw [h, det_mul, det_translate, one_mul]

end OrbitProof.Wr
