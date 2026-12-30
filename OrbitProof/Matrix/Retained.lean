module

public import OrbitProof.Matrix.Positive

/-! No sequence of violations can retain the same nonempty set of rows. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Matrix Finset Filter Real

variable {I J H F T : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq I]
    [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {e : F →+* ℂ}

theorem retained [Nonempty I] {X : Matrix I J F} {Y : Matrix I H F} {b : I → F}
    (hx : ∀ i j, (e (X i j)).im = 0) (hy : ∀ i j, (e (Y i j)).im = 0)
    (hb : ∀ i, (e (b i)).im = 0) (hr : FormalRank χ ρ X) (hw : WeightBound e χ ρ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {τ δ r : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr' : 0 < r) (hr'' : r ≤ 1)
    (q : ℕ → J → ℤ) (h : ℕ → H → ℤ) (p : ℕ → I → ℤ)
    (hA : Tendsto (fun n ↦ vecHeight (q n)) atTop atTop)
    (hq : ∀ n, 1 ≤ vecHeight (q n))
    (hh : ∀ n j, |(h n j : ℝ)| ≤ vecHeight (q n) ^ (1-τ))
    (he : ∀ n i, residual e X Y b (q n) (h n) (p n) i < vecHeight (q n) ^ (1-r))
    (hv : ∀ n, (∏ j, out S (q n j)) * (∏ j, out S (h n j)) * (∏ i, out S (p n i)) *
        (∏ i, residual e X Y b (q n) (h n) (p n) i) <
      vecHeight (q n) ^ ((Fintype.card I : ℝ) - δ)) : False := by
  have hH n := zero_lt_one.trans_le (hq n)
  have hle n := pack_height (q n) (h n) (p n) (hH n)
  apply no_excess Y b hr hw hS hτ hτ' hδ hδ' hr' hr''
    (fun n ↦ pack (q n) (h n) (p n)) (tendsto_atTop_mono hle hA)
    (fun n ↦ pack_small _ hτ' (hq n) (hh n))
  · intro n i
    rw [← residual_eq _ _ _ _ hx hy hb]
    exact (he n i).le.trans (rpow_le_rpow (hH n).le (hle n) (sub_nonneg.mpr hr''))
  · intro n
    rw [pack_out]
    simp_rw [← residual_eq _ _ _ _ hx hy hb]
    have hi : 1 ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
    exact (hv n).trans_le (rpow_le_rpow (hH n).le (hle n) (sub_nonneg.mpr (hδ'.trans hi)))

end OrbitProof.Products
