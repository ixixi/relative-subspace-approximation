module

public import OrbitProof.Matrix.Encode

/-! Coordinates for simultaneous approximation with small parameters. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Finset Real Matrix

variable {I J H F : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq I] [Field F]

def pack (q : J → ℤ) (h : H → ℤ) (p : I → ℤ) : (J ⊕ I) ⊕ Option H → ℤ :=
  Sum.elim (Sum.elim q p) (fun j ↦ j.elim 1 h)

def augmented (X : Matrix I J F) (Y : Matrix I H F) (b : I → F) :
    Matrix I ((J ⊕ I) ⊕ Option H) F :=
  fromCols (fromCols X (-1)) (of fun i j ↦ j.elim (b i) (Y i))

def residual (e : F →+* ℂ) (X : Matrix I J F) (Y : Matrix I H F) (b : I → F)
    (q : J → ℤ) (h : H → ℤ) (p : I → ℤ) (i : I) : ℝ :=
  |(∑ j, (e (X i j)).re * (q j : ℝ)) + (∑ j, (e (Y i j)).re * (h j : ℝ)) +
    (e (b i)).re - (p i : ℝ)|

omit [DecidableEq I] in
theorem pack_height (q : J → ℤ) (h : H → ℤ) (p : I → ℤ) (hq : 0 < vecHeight q) :
    vecHeight q ≤ vecHeight (pack q h p) := by
  obtain ⟨j,hj⟩ := height_eq hq
  rw [← hj, ← Int.norm_eq_abs]
  exact norm_le_vecHeight (pack q h p) (.inl (.inl j))

omit [DecidableEq I] in
theorem pack_out (S : Finset ℕ) (q : J → ℤ) (h : H → ℤ) (p : I → ℤ) :
    (∏ j, out S (pack q h p j)) =
    (∏ j, out S (q j)) * (∏ j, out S (h j)) * (∏ i, out S (p i)) := by
  have hone : out S 1 = 1 := by simp [out]
  simp [Fintype.prod_sum_type,Fintype.prod_option,pack,hone,Option.elim]
  ring

theorem residual_eq (e : F →+* ℂ) (X : Matrix I J F) (Y : Matrix I H F) (b : I → F)
    (hx : ∀ i j, (e (X i j)).im = 0) (hy : ∀ i j, (e (Y i j)).im = 0)
    (hb : ∀ i, (e (b i)).im = 0) (q : J → ℤ) (h : H → ℤ) (p : I → ℤ) (i : I) :
    residual e X Y b q h p i = err e (augmented X Y b) (pack q h p) i := by
  unfold residual err
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  have r (x : F) (hr : (e x).im = 0) : ((e x).re : ℂ) = e x := by
    apply Complex.ext <;> simp [hr]
  simp [Fintype.sum_sum_type,Fintype.sum_option,pack,augmented,Option.elim,one_apply,
    apply_ite e, ite_mul, Complex.ofReal_sum,fun i j ↦ r _ (hx i j),
    fun i j ↦ r _ (hy i j),fun i ↦ r _ (hb i)]
  ring

omit [DecidableEq I] in
theorem pack_small {q : J → ℤ} {h : H → ℤ} (p : I → ℤ) {τ : ℝ} (hτ : τ ≤ 1)
    (hq : 1 ≤ vecHeight q) (hh : ∀ j, |(h j : ℝ)| ≤ vecHeight q ^ (1-τ)) (j : Option H) :
    ‖pack q h p (.inr j)‖ ≤ vecHeight (pack q h p) ^ (1-τ) := by
  rw [Int.norm_eq_abs]
  apply le_trans _ (rpow_le_rpow (zero_le_one.trans hq) (pack_height q h p
    (zero_lt_one.trans_le hq)) (sub_nonneg.mpr hτ))
  cases j with
  | none => simpa [pack,Option.elim] using one_le_rpow hq (sub_nonneg.mpr hτ)
  | some j => exact hh j

end OrbitProof.Products
