module

public import OrbitProof.Examples.Dirichlet

/-! Ordinary polynomial height, including the constant coefficient. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Polynomial

variable {d : ℕ}

def powerMatrix (x : ℝ) (d : ℕ) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ j => x ^ (j.val + 1)

def encode (q : Fin d → ℤ) (p : Fin 1 → ℤ) : ℤ[X] :=
  (∑ i, C (q i) * X ^ (i.val + 1)) - C (p 0)

theorem encode_eval (x : ℝ) (q : Fin d → ℤ) (p : Fin 1 → ℤ) :
    aeval x (encode q p) = error (powerMatrix x d) q p 0 := by
  simp [encode, error, powerMatrix, mul_comm]

theorem encode_zero (q : Fin d → ℤ) (p : Fin 1 → ℤ) :
    (encode q p).coeff 0 = -p 0 := by
  simp [encode]

theorem encode_succ (q : Fin d → ℤ) (p : Fin 1 → ℤ) (i : Fin d) :
    (encode q p).coeff (i.val+1) = q i := by
  simp only [encode, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
  simp [Fin.val_inj]

theorem encode_degree (q : Fin d → ℤ) (p : Fin 1 → ℤ) : (encode q p).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have he (i : Fin d) : n ≠ i.val+1 := by omega
  simp only [encode, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C]
  simp [he, show n ≠ 0 by omega]

theorem exists_encoding (P : ℤ[X]) (h : P.natDegree ≤ d) :
    ∃ (q : Fin d → ℤ) (p : Fin 1 → ℤ), P = encode q p := by
  let q := fun i : Fin d => P.coeff (i.val+1)
  let p := fun _ : Fin 1 => -P.coeff 0
  refine ⟨q,p,?_⟩
  ext i
  cases i with
  | zero => simp [encode_zero, p]
  | succ i =>
    by_cases hi : i < d
    · exact (encode_succ q p ⟨i, hi⟩).symm
    · rw [natDegree_le_iff_coeff_eq_zero.mp h _ (by omega),
        natDegree_le_iff_coeff_eq_zero.mp (encode_degree q p) _ (by omega)]

def polyHeight (P : ℤ[X]) : ℝ := ↑(P.support.sup fun i => (P.coeff i).natAbs)

theorem coeff_bound (P : ℤ[X]) (i : ℕ) : |(P.coeff i : ℝ)| ≤ polyHeight P := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, polyHeight]
  by_cases hi : i ∈ P.support
  · exact_mod_cast Finset.le_sup (f := fun j => (P.coeff j).natAbs) hi
  · simp [notMem_support_iff.mp hi]

theorem vecHeight_le_iff {q : Fin d → ℤ} {B : ℝ} (hB : 0 ≤ B) :
    vecHeight q ≤ B ↔ ∀ i, |(q i : ℝ)| ≤ B := by
  refine ⟨fun h i => (height_ge _ i).trans h, fun h => ?_⟩
  by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
  · obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup _ hd (fun i => (q i).natAbs)
    rw [vecHeight, hj]
    simpa using h j
  rw [vecHeight, Finset.not_nonempty_iff_eq_empty.mp hd]
  simpa using hB

theorem encode_height (q : Fin d → ℤ) (p : Fin 1 → ℤ) :
    polyHeight (encode q p) = max (vecHeight q) |(p 0 : ℝ)| := by
  apply le_antisymm
  · by_cases hn : (encode q p).support.Nonempty
    · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup _ hn
        (fun i => ((encode q p).coeff i).natAbs)
      rw [polyHeight, he, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      cases i with
      | zero => simp [encode_zero]
      | succ i =>
        have hle := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans (encode_degree q p)
        rw [encode_succ q p (⟨i, by omega⟩ : Fin d)]
        exact (height_ge _ _).trans (le_max_left _ _)
    rw [polyHeight, Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [vecHeight]
  · apply max_le
    · rw [vecHeight_le_iff (by unfold polyHeight; positivity)]
      intro i
      simpa only [encode_succ] using coeff_bound (encode q p) (i.val+1)
    · simpa [encode_zero] using coeff_bound (encode q p) 0

theorem height_control {x : ℝ} {q : Fin d → ℤ} {p : Fin 1 → ℤ} (hq : q ≠ 0)
    (he : |error (powerMatrix x d) q p 0| ≤ 1) :
    polyHeight (encode q p) ≤ numeratorCost (powerMatrix x d) * vecHeight q := by
  rw [encode_height]
  refine max_le (le_mul_of_one_le_left (zero_lt_one.trans_le (height_pos hq)).le
    (cost_ge_one _)) ?_
  have hb := numerator_bound hq 0 he
  rw [out_empty] at hb
  exact (le_max_right _ _).trans hb

end OrbitProof.Approx
