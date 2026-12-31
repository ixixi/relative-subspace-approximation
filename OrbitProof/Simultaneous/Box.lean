module

public import OrbitProof.Examples.Pigeonhole
public import OrbitProof.Matrix.Encode
public import OrbitProof.Matrix.ProductSpec

/-! Weighted boxes with separate subdivisions in every output coordinate. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Finset

variable {I D : Type} [Fintype I] [Fintype D]

def residual (A : Matrix I D ℝ) (u : D → ℤ) (p : I → ℤ) (i : I) : ℝ :=
  (∑ j, A i j * (u j : ℝ)) - (p i : ℝ)

/-- The homogeneous lower bound with arbitrary integer numerators. -/
def Lower (A : Matrix I D ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, ∀ (u : D → ℤ) (p : I → ℤ), T ≤ vecHeight u →
      vecHeight u ^ ((Fintype.card I : ℝ) - ε) ≤
        (∏ j, out S (u j)) * (∏ i, out S (p i)) * ∏ i, |residual A u p i|

theorem of_shift {F : Type} [Field F] {e : F →+* ℂ} {A : Matrix I D F}
    (h : ShiftBound e A) : Lower (A.map fun x => (e x).re) := by
  intro S hs ε hε
  obtain ⟨T, _, hT⟩ := h 0 (by simp) S hs ε hε
  exact ⟨T, fun u p hu => by simpa [residual] using hT u p hu⟩

/-- The scale parameter is the logarithm of the common box parameter. -/
def InBox (A : Matrix I D ℝ) (a : D → ℝ) (w : I → ℝ) (t : ℝ)
    (u : D → ℤ) (p : I → ℤ) : Prop :=
  u ≠ 0 ∧ (∀ j, |(u j : ℝ)| ≤ exp (a j * t)) ∧
    ∀ i, |residual A u p i| ≤ 2 * exp (-(w i * t))

/-- A different integral subdivision may be used in each coordinate, including
a single subdivision for a zero output weight. -/
theorem weighted_box [Nonempty D] (A : Matrix I D ℝ) {a : D → ℝ} {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ j, a j = ∑ i, w i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ u p, InBox A a w t u p := by
  classical
  let B j := ⌊exp (a j * t)⌋₊
  let L i := ⌊exp (w i * t)⌋₊
  have hL (i) : 0 < L i := Nat.floor_pos.mpr (one_le_exp_iff.mpr (mul_nonneg (hw i) ht))
  have hc : (∏ i, (L i : ℝ)) < ∏ j, ((B j + 1 : ℕ) : ℝ) := by
    calc
      _ ≤ ∏ i, exp (w i * t) := prod_le_prod₀ (by intros; positivity)
        (fun i _ => Nat.floor_le (exp_pos _).le)
      _ = ∏ j, exp (a j * t) := by rw [← exp_sum, ← exp_sum, ← sum_mul, ← sum_mul, hs]
      _ < _ := prod_lt_prod_of_nonempty₀ (by intros; positivity)
        (fun j _ => by simpa [B] using Nat.lt_floor_add_one (exp (a j * t))) univ_nonempty
  let U := ∀ j, Fin (B j + 1)
  let s (x : U) (i : I) := ∑ j, A i j * (x j).val
  let f (x : U) (i : I) := Approx.binIndex (L i) (hL i) (s x i)
  have hcard : Fintype.card (∀ i, Fin (L i)) < Fintype.card U := by
    simp only [U, Fintype.card_pi, Fintype.card_fin]
    exact_mod_cast hc
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let u (j : D) : ℤ := (x j).val - (y j).val
  let p (i : I) : ℤ := ⌊s x i⌋ - ⌊s y i⌋
  refine ⟨u, p, ?_, ?_, ?_⟩
  · intro h
    apply hxy
    funext j
    apply Fin.ext
    have he : (x j).val - ((y j).val : ℤ) = 0 := congrFun h j
    omega
  · intro j
    have hb : (u j).natAbs ≤ B j := by
      unfold u
      have := (x j).isLt
      have := (y j).isLt
      omega
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (exp_pos _).le)
  · intro i
    have he : residual A u p i = Int.fract (s x i) - Int.fract (s y i) := by
      simp only [residual, u, p, Int.cast_sub, Int.cast_natCast, mul_sub, sum_sub_distrib,
        Int.fract, s]
      ring
    rw [he]
    refine (Approx.same_bin (congrFun hf i)).le.trans ?_
    rw [exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by exact_mod_cast hL i) (exp_pos _)]
    have hi : 1 ≤ (L i : ℝ) := by exact_mod_cast hL i
    have hh : exp (w i * t) < (L i : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

end OrbitProof.Simultaneous
