module

public import OrbitProof.Algebra.Rows
public import OrbitProof.Examples.Dirichlet

/-! Nonvanishing from single-row tests and the simultaneous approximation scale. -/

@[expose] public noncomputable section

namespace OrbitProof

open Approx Matrix

variable {Ω : IntermediateField k ℂ} {n m : ℕ}

theorem R0.single_error {X : Matrix (Fin n) (Fin m) (composite Ω)}
    (hx : R0 X) (hr : ∀ i j, (X i j : ℂ).im = 0) {q : Fin m → ℤ} (hq : q ≠ 0)
    (p : Fin n → ℤ) (i : Fin n) :
    error (X.map fun t => (t : ℂ).re) q p i ≠ 0 := by
  let s : Finset (Fin n) := {i}
  let u : s := ⟨i,Finset.mem_singleton_self i⟩
  have hu (r : s) : r.val = i := Finset.mem_singleton.mp r.property
  let _ : Unique s := ⟨⟨u⟩,fun r => Subtype.ext (hu r)⟩
  let A : Matrix (Fin m ⊕ ↥s) s orbitClosure := Matrix.of fun a _ =>
    Sum.elim (fun j => (q j : orbitClosure)) (fun r : s => (p r.val : orbitClosure)) a
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hq
  have hA : LinearIndependent orbitClosure A.col := by
    apply LinearIndependent.of_subsingleton u
    intro h
    have h' : (q j : orbitClosure) = 0 := congrFun h (.inl j)
    exact hj (Int.cast_eq_zero.mp h')
  have h := hx.rows s A hA
  rw [map_error, det_unique] at h
  intro he
  apply h
  have cast (z : ℤ) : ((z : orbitClosure) : ℂ) = (z : ℂ) :=
    map_intCast (algebraMap orbitClosure ℂ) z
  simp only [mul_apply, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    Matrix.map_apply, Matrix.submatrix_apply, id_eq, Fintype.sum_unique, Matrix.neg_apply,
    Matrix.one_apply_eq, A, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, hu,
    cast, neg_one_mul]
  rw [← sub_eq_add_neg]
  have he' : (∑ j, (X i j : ℂ).re * (q j : ℝ)) - p i = 0 := he
  have hr' (j) : Complex.ofReal (X i j : ℂ).re = (X i j : ℂ) :=
    Complex.ext rfl (hr i j).symm
  simpa only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_zero, hr'] using congrArg Complex.ofReal he'

theorem R0.simultaneous {X : Matrix (Fin n) (Fin m) (composite Ω)}
    (hx : R0 X) (hr : ∀ i j, (X i j : ℂ).im = 0) (hn : 0 < n) (hm : 0 < m) (A : ℝ) :
    let Y := X.map fun t => (t : ℂ).re
    ∃ (L : ℕ) (q : Fin m → ℤ) (p : Fin n → ℤ), 0 < L ∧ q ≠ 0 ∧
      A ≤ vecHeight q ∧ vecHeight q ≤ (L : ℝ) ^ n ∧
      ∀ i, 0 < |error Y q p i| ∧ |error Y q p i| < vecHeight q ^ (-(m : ℝ)/n) := by
  let Y := X.map fun t => (t : ℂ).re
  have hy : Nonresonant Y := fun _ p hq => ⟨⟨0,hn⟩, hx.single_error hr hq p _⟩
  have hcard (L : ℕ) (_ : 0 < L) : (L ^ m) ^ n < ∏ _ : Fin m, (L ^ n + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm m n, pow_mul]
    exact Nat.pow_lt_pow_left (by omega) hm.ne'
  obtain ⟨L,q,p,hL,hq,hA,hb,he⟩ :=
    box_escape hy (B := fun L _ => L ^ n) hm hcard A
  have hH : vecHeight q ≤ (L : ℝ) ^ n := by simpa using height_le hb
  refine ⟨L,q,p,hL,hq,hA,hH,fun i => ⟨abs_pos.mpr (hx.single_error hr hq p i),?_⟩⟩
  apply (he i).trans_le
  have hp := zero_lt_one.trans_le (height_pos hq)
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos hp hH (show -(m:ℝ)/n ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))
  rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_mul (by positivity),
    mul_div_cancel₀ _ (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]

end OrbitProof
