module

public import Mathlib

/-! Taylor coefficients and explicit polynomial remainders. -/

@[expose] public noncomputable section

namespace OrbitProof.Wr

open Polynomial Matrix

variable {K : Type*} [Field K] {n m : ℕ}

def remPower (x : K) (n t : ℕ) : K[X] := X ^ t %ₘ (X - C x) ^ n

theorem remPower_bound (x : K) (t : ℕ) (hn : 0 < n) :
    (remPower x n t).natDegree < n := by
  have hd : ((X - C x) ^ n).natDegree = n := by simp [natDegree_pow]
  have h1 : (X - C x) ^ n ≠ 1 := fun h => by rw [h, natDegree_one] at hd; omega
  exact (natDegree_modByMonic_lt _ ((monic_X_sub_C x).pow n) h1).trans_eq hd

theorem remPower_taylor (x : K) (t : ℕ) {i : ℕ} (hi : i < n) :
    (taylor x (remPower x n t)).coeff i = (taylor x (X ^ t)).coeff i := by
  have h : X ^ n ∣ taylor x (X ^ t) - taylor x (remPower x n t) := by
    let Q := (X ^ t) /ₘ (X - C x) ^ n
    have hq : X ^ t - remPower x n t = (X - C x) ^ n * Q :=
      sub_eq_iff_eq_add.mpr ((add_comm _ _).trans (modByMonic_add_div _ _)).symm
    rw [← map_sub, hq, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right]
    exact dvd_mul_right _ _
  have h' := (X_pow_dvd_iff.mp h) i hi
  rw [coeff_sub, sub_eq_zero] at h'
  exact h'.symm

/-- The concrete formula used for the comparison theorem. -/
def remainderMatrix (n m : ℕ) (x : K) : Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j => ∑ l ∈ Finset.range n,
    (↑(Nat.choose (n+j.val) l) : K) * (↑(Nat.choose l i.val) : K) *
    (-1 : K) ^ (l-i.val) * x ^ (n+j.val-i.val)

theorem remainder_eq (x : K) (i : Fin n) (j : Fin m) :
    remainderMatrix n m x i j = (remPower x n (n+j.val)).coeff i.val := by
  let P := remPower x n (n+j.val)
  have hdeg : (taylor x P).natDegree < n := by
    rw [natDegree_taylor]
    exact remPower_bound _ _ (Nat.zero_lt_of_lt i.isLt)
  have he := congrArg (taylor (-x)) ((taylor x P).as_sum_range_C_mul_X_pow' hdeg)
  rw [taylor_taylor, neg_add_cancel, taylor_zero, map_sum] at he
  change remainderMatrix n m x i j = P.coeff i.val
  rw [he, finsetSum_coeff, remainderMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.mp hl
  rw [taylor_mul, taylor_C, coeff_C_mul, taylor_X_pow, coeff_X_add_C_pow]
  unfold P
  rw [remPower_taylor _ _ hl', taylor_X_pow, coeff_X_add_C_pow]
  by_cases hi : i.val ≤ l
  · rw [show n+j.val-i.val = (n+j.val-l) + (l-i.val) by omega, pow_add, neg_pow]
    ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hi)]
    simp

theorem remainder_map {L : Type*} [Field L] (f : K →+* L) (x : K) (n m : ℕ) :
    (remainderMatrix n m x).map f = remainderMatrix n m (f x) := by
  ext i j
  simp [remainderMatrix]

def translate (n : ℕ) (x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (taylor x (X ^ j.val)).coeff i.val

theorem translate_remainder (x : K) (i : Fin n) (j : Fin m) :
    (translate n x * remainderMatrix n m x) i j =
      (taylor x (X ^ (n+j.val))).coeff i.val := by
  let P := remPower x n (n+j.val)
  have he := congrArg (taylor x) (P.as_sum_range_C_mul_X_pow'
    (remPower_bound _ _ (Nat.zero_lt_of_lt i.isLt)))
  rw [map_sum] at he
  rw [← remPower_taylor _ _ i.isLt, show remPower x n (n+j.val) = P from rfl,
    he, finsetSum_coeff, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  rw [remainder_eq, taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl

end OrbitProof.Wr
