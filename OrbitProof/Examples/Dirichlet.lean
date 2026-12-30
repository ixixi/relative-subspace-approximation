module

public import OrbitProof.Examples.Height

/-! Approximation along arbitrarily large integer vectors. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

variable {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}

theorem box_escape (hx : Nonresonant X)
    {B : ℕ → Fin m → ℕ} {b : ℕ} (hb : 0 < b)
    (hc : ∀ L, 0 < L → (L ^ b) ^ n < ∏ j, (B L j + 1)) (A : ℝ) :
    ∃ (L : ℕ) (q : Fin m → ℤ) (p : Fin n → ℤ),
      0 < L ∧ q ≠ 0 ∧ A ≤ vecHeight q ∧ (∀ j, (q j).natAbs ≤ B L j) ∧
      ∀ i, |error X q p i| < ((L : ℝ) ^ b)⁻¹ := by
  choose u v hu huB he using (fun a : ℕ => rectangular X (B (a+1))
    ((a+1)^b) (by positivity) (hc (a+1) (Nat.succ_pos _)))
  have ht : Tendsto (fun a : ℕ => (((a+1)^b : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
    simp only [Nat.cast_pow]
    exact ((tendsto_pow_atTop hb.ne').comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).inv_tendsto_atTop
  have hlim (i : Fin n) : Tendsto (fun a => error X (u a) (v a) i) atTop (nhds 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun a => (he a i).le) ht
  obtain ⟨a,ha⟩ := ((escape hx hu hlim).eventually (eventually_ge_atTop A)).exists
  exact ⟨a+1, u a, v a, Nat.succ_pos _, hu a, ha, huB a, fun i => by simpa using he a i⟩

theorem dirichlet (hx : Nonresonant X) (hm : 0 < m) (A : ℝ) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ A ≤ vecHeight q ∧
      (∀ i, |error X q p i| ≤ 1) ∧
      (∏ i, |error X q p i|) * vecHeight q ^ m ≤ 1 := by
  have hcard (L : ℕ) (_ : 0 < L) : (L ^ m) ^ n < ∏ _ : Fin m, (L ^ n + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm m n, pow_mul]
    exact Nat.pow_lt_pow_left (by omega) hm.ne'
  obtain ⟨L,q,p,hL,hq,hA,hb,he⟩ :=
    box_escape hx (B := fun L _ => L ^ n) hm hcard A
  have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hH : vecHeight q ≤ (L : ℝ) ^ n := by simpa using height_le hb
  have hp := zero_lt_one.trans_le (height_pos hq)
  refine ⟨q,p,hq,hA,fun i => (he i).le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL')), ?_⟩
  calc
    _ ≤ (∏ _ : Fin n, ((L : ℝ) ^ m)⁻¹) * ((L : ℝ) ^ n) ^ m :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => (he i).le))
        (pow_le_pow_left₀ hp.le hH _) (by positivity) (by positivity)
    _ = 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
        ← pow_mul, mul_comm m n, inv_mul_cancel₀ (by positivity)]

theorem denominator_product (q : Fin m → ℤ) (hq : q ≠ 0) :
    ∏ j, out ∅ (q j) ≤ vecHeight q ^ m := by
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun j _ => (out_empty_pos (q j)).le) (fun j _ => denominator_bound hq j)

theorem numerator_product {q : Fin m → ℤ} {p : Fin n → ℤ} (hq : q ≠ 0)
    (he : ∀ i, |error X q p i| ≤ 1) :
    ∏ i, out ∅ (p i) ≤ (numeratorCost X * vecHeight q) ^ n := by
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => (out_empty_pos (p i)).le) (fun i _ => numerator_bound hq i (he i))

end OrbitProof.Approx
