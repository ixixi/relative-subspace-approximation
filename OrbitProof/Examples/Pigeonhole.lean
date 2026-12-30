module

public import OrbitProof.Estimates.WeightSpec

/-! Rectangular simultaneous approximation by the pigeonhole principle. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

variable {n m : ℕ}

def error (X : Matrix (Fin n) (Fin m) ℝ) (q : Fin m → ℤ) (p : Fin n → ℤ)
    (i : Fin n) : ℝ := (∑ j, X i j * (q j : ℝ)) - (p i : ℝ)

def binIndex (L : ℕ) (hL : 0 < L) (x : ℝ) : Fin L :=
  ⟨⌊(L : ℝ) * Int.fract x⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg _))]
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one x)⟩

theorem same_bin {L : ℕ} {hL : 0 < L} {x y : ℝ}
    (h : binIndex L hL x = binIndex L hL y) : |Int.fract x - Int.fract y| < (L : ℝ)⁻¹ := by
  have he : ⌊(L : ℝ) * Int.fract x⌋₊ = ⌊(L : ℝ) * Int.fract y⌋₊ := congrArg Fin.val h
  have hb (z : ℝ) := Nat.floor_le (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg z))
  have ha (z : ℝ) := Nat.lt_floor_add_one ((L : ℝ) * Int.fract z)
  rw [← one_div, lt_div_iff₀' (by positivity), ← abs_of_pos (by positivity : 0 < (L : ℝ)),
    ← abs_mul, abs_lt]
  constructor <;> linarith [hb x, hb y, ha x, ha y,
    congrArg (fun a : ℕ => (a : ℝ)) he]

theorem rectangular (X : Matrix (Fin n) (Fin m) ℝ) (B : Fin m → ℕ)
    (L : ℕ) (hL : 0 < L) (hc : L ^ n < ∏ j, (B j + 1)) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ (∀ j, (q j).natAbs ≤ B j) ∧
      ∀ i, |error X q p i| < (L : ℝ)⁻¹ := by
  let A := ∀ j, Fin (B j + 1)
  let s (v : A) (i : Fin n) := ∑ j, X i j * (v j).val
  let f (v : A) (i : Fin n) := binIndex L hL (s v i)
  have hcard : Fintype.card (Fin n → Fin L) < Fintype.card A := by
    simpa [A] using hc
  obtain ⟨u, v, huv, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let q (j : Fin m) : ℤ := (u j).val - (v j).val
  let p (i : Fin n) : ℤ := ⌊s u i⌋ - ⌊s v i⌋
  refine ⟨q, p, ?_, ?_, ?_⟩
  · intro h
    apply huv
    funext j
    apply Fin.ext
    have he : (u j).val - ((v j).val : ℤ) = 0 := congrFun h j
    omega
  · intro j
    unfold q
    have := (u j).isLt
    have := (v j).isLt
    omega
  · intro i
    have he : error X q p i = Int.fract (s u i) - Int.fract (s v i) := by
      simp only [error, q, p, Int.cast_sub, Int.cast_natCast, mul_sub, Finset.sum_sub_distrib,
        Int.fract, s]
      ring
    rw [he]
    exact same_bin (congrFun hf i)

theorem height_le {q : Fin m → ℤ} {B : ℕ} (hq : ∀ j, (q j).natAbs ≤ B) :
    vecHeight q ≤ (B : ℝ) := by
  unfold vecHeight
  exact_mod_cast Finset.sup_le fun j _ => hq j

theorem height_ge (q : Fin m → ℤ) (j : Fin m) : |(q j : ℝ)| ≤ vecHeight q := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, vecHeight]
  exact_mod_cast Finset.le_sup (f := fun i => (q i).natAbs) (Finset.mem_univ j)

theorem height_pos {q : Fin m → ℤ} (hq : q ≠ 0) : 1 ≤ vecHeight q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  exact le_trans (by exact_mod_cast Int.one_le_abs (show q j ≠ 0 from hj)) (height_ge q j)

theorem square_boxes (X : Matrix (Fin n) (Fin m) ℝ) (hm : 0 < m)
    (L : ℕ) (hL : 0 < L) :
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ vecHeight q ≤ (L : ℝ) ^ n ∧
      ∀ i, |error X q p i| < ((L : ℝ) ^ m)⁻¹ := by
  have hcard : (L ^ m) ^ n < ∏ _ : Fin m, (L ^ n + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm m n, pow_mul]
    exact Nat.pow_lt_pow_left (by omega) hm.ne'
  obtain ⟨q,p,hq,hb,he⟩ := rectangular X (fun _ => L ^ n) (L ^ m) (by positivity) hcard
  exact ⟨q, p, hq, by simpa using height_le hb, fun i => by simpa using he i⟩

end OrbitProof.Approx
