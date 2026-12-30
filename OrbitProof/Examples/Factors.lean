module

public import OrbitProof.Examples.Dirichlet

/-! Integer factors on the same unbounded family of approximants. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter Finset

variable {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {q : Fin m → ℤ} {p : Fin n → ℤ}

def factor (q : Fin m → ℤ) (p : Fin n → ℤ) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun j => out ∅ (q j)) (fun i => out ∅ (p i))

def rest (X : Matrix (Fin n) (Fin m) ℝ) (q : Fin m → ℤ) (p : Fin n → ℤ)
    (a : Fin m ⊕ Fin n) : ℝ :=
  (∏ b ∈ univ.erase a, factor q p b) * ∏ i, |error X q p i|

theorem factor_ge_one (q : Fin m → ℤ) (p : Fin n → ℤ) (a : Fin m ⊕ Fin n) : 1 ≤ factor q p a := by
  cases a <;> simp [factor, out_empty]

theorem factor_prod (q : Fin m → ℤ) (p : Fin n → ℤ) :
    ∏ a, factor q p a = (∏ j, out ∅ (q j)) * ∏ i, out ∅ (p i) := by
  rw [Fintype.prod_sum_type]
  rfl

theorem factor_bound (hq : q ≠ 0) (he : ∀ i, |error X q p i| ≤ 1)
    (a : Fin m ⊕ Fin n) : factor q p a ≤ numeratorCost X * vecHeight q := by
  cases a with
  | inl j =>
    exact (denominator_bound hq j).trans (le_mul_of_one_le_left
      (zero_le_one.trans (height_pos hq)) (cost_ge_one X))
  | inr i => exact numerator_bound hq i (he i)

theorem rest_nonneg (X : Matrix (Fin n) (Fin m) ℝ) (q : Fin m → ℤ) (p : Fin n → ℤ)
    (a : Fin m ⊕ Fin n) : 0 ≤ rest X q p a :=
  mul_nonneg (prod_nonneg fun _ _ => zero_le_one.trans (factor_ge_one ..)) (by positivity)

theorem combine (X : Matrix (Fin n) (Fin m) ℝ) (q : Fin m → ℤ) (p : Fin n → ℤ)
    (a : Fin m ⊕ Fin n) :
    factor q p a * rest X q p a =
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * ∏ i, |error X q p i| := by
  rw [rest, ← mul_assoc, mul_prod_erase _ _ (mem_univ a), factor_prod]

theorem product_bound (hq : q ≠ 0)
    (hD : (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1)
    (f : Fin m ⊕ Fin n → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hf' : ∀ a, f a ≤ numeratorCost X * vecHeight q) :
    (∏ a, f a) * (∏ i, |error X q p i|) ≤ numeratorCost X ^ (m+n) * vecHeight q ^ n := by
  have hH := zero_lt_one.trans_le (height_pos hq)
  have hK := cost_pos X
  calc
    _ ≤ (∏ _ : Fin m ⊕ Fin n, numeratorCost X * vecHeight q) * (∏ i, |error X q p i|) :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun a _ => hf a) (fun a _ => hf' a)) (by positivity)
    _ = numeratorCost X ^ (m+n) * vecHeight q ^ n *
        ((∏ i, |error X q p i|) * vecHeight q ^ m) := by
      rw [prod_const, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, mul_pow,
        pow_add (vecHeight q)]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hD

theorem rest_bound (hq : q ≠ 0) (he : ∀ i, |error X q p i| ≤ 1)
    (hD : (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1)
    (a : Fin m ⊕ Fin n) :
    vecHeight q * rest X q p a ≤ numeratorCost X ^ (m+n) * vecHeight q ^ n := by
  let f (b : Fin m ⊕ Fin n) := if a = b then vecHeight q else factor q p b
  have hH := zero_le_one.trans (height_pos hq)
  have h := product_bound hq hD f (fun b => by
    unfold f
    split
    · exact hH
    · exact zero_le_one.trans (factor_ge_one ..)) (fun b => by
      unfold f
      split
      · exact le_mul_of_one_le_left hH (cost_ge_one X)
      · exact factor_bound hq he _)
  rw [← mul_prod_erase _ _ (mem_univ a), show f a = vecHeight q by simp [f],
    show ∏ b ∈ univ.erase a, f b = ∏ b ∈ univ.erase a, factor q p b from
      prod_congr rfl fun b hb => ite_eq_right (mem_erase.mp hb).1.symm, mul_assoc] at h
  exact h

theorem factor_lower (hq : q ≠ 0) (he : ∀ i, |error X q p i| ≤ 1)
    (hD : (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1)
    {δ : ℝ} (hL : vecHeight q ^ ((n : ℝ) - δ) ≤
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * ∏ i, |error X q p i|)
    (a : Fin m ⊕ Fin n) :
    vecHeight q ^ (1 - δ) ≤ numeratorCost X ^ (m+n) * factor q p a := by
  have hH := zero_lt_one.trans_le (height_pos hq)
  apply le_of_mul_le_mul_right _ (pow_pos hH n)
  calc
    _ = vecHeight q * vecHeight q ^ ((n : ℝ) - δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hH, show 1-δ+n = 1+((n:ℝ)-δ) by ring,
        Real.rpow_add hH, Real.rpow_one]
    _ ≤ vecHeight q * (factor q p a * rest X q p a) :=
      mul_le_mul_of_nonneg_left (by rwa [combine]) hH.le
    _ = factor q p a * (vecHeight q * rest X q p a) := mul_left_comm ..
    _ ≤ _ := by
      rw [mul_comm (numeratorCost X ^ _) (factor q p a), mul_assoc]
      exact mul_le_mul_of_nonneg_left (rest_bound hq he hD a)
        (zero_le_one.trans (factor_ge_one ..))

end OrbitProof.Approx
