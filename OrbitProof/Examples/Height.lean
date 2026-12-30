module

public import OrbitProof.Examples.Pigeonhole

/-! Bounds on numerator heights and escape from finite boxes. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

variable {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {q : Fin m → ℤ} {p : Fin n → ℤ}

def numeratorCost (X : Matrix (Fin n) (Fin m) ℝ) := 1 + ∑ i, ∑ j, |X i j|

theorem cost_ge_one (X : Matrix (Fin n) (Fin m) ℝ) : 1 ≤ numeratorCost X :=
  le_add_of_nonneg_right (by positivity)

theorem cost_pos (X : Matrix (Fin n) (Fin m) ℝ) : 0 < numeratorCost X :=
  zero_lt_one.trans_le (cost_ge_one X)

theorem out_empty (z : ℤ) : out ∅ z = max 1 |(z : ℝ)| := by
  by_cases h : z = 0
  · simp [h, out]
  have hz : 1 ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [max_eq_right hz, out, ite_eq_right h, ← Int.cast_abs, ← Int.natCast_natAbs]
  simp

theorem denominator_bound (hq : q ≠ 0) (j : Fin m) : out ∅ (q j) ≤ vecHeight q := by
  rw [out_empty]
  exact max_le (height_pos hq) (height_ge q j)

theorem out_empty_pos (z : ℤ) : 0 < out ∅ z := by rw [out_empty]; positivity

theorem numerator_bound (hq : q ≠ 0) (i : Fin n) (he : |error X q p i| ≤ 1) :
    out ∅ (p i) ≤ numeratorCost X * vecHeight q := by
  have hq' := height_pos hq
  have hq0 := zero_lt_one.trans_le hq'
  rw [out_empty]
  refine max_le (one_le_mul_of_one_le_of_one_le (cost_ge_one X) hq') ?_
  have he' : (p i : ℝ) = ∑ j, X i j * (q j : ℝ) - error X q p i := by unfold error; ring
  rw [he', numeratorCost, add_mul, one_mul, add_comm]
  apply (abs_sub _ _).trans
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (he.trans hq')
  have hi : ∑ j, |X i j| ≤ ∑ k, ∑ j, |X k j| :=
    Finset.single_le_sum (f := fun k => ∑ j, |X k j|) (by intros; positivity)
      (Finset.mem_univ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hi hq0.le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (height_ge q j) (abs_nonneg _)

def Nonresonant (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 → ∃ i, error X q p i ≠ 0

/-- Homogeneous, empty-prime instance of the numerator estimate. -/
def Lower (X : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ (q : Fin m → ℤ) (p : Fin n → ℤ), T ≤ vecHeight q →
    vecHeight q ^ ((n : ℝ) - ε) ≤
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * ∏ i, |error X q p i|

theorem Lower.nonresonant (h : Lower X) (hn : 0 < n) : Nonresonant X := by
  intro q p hq
  by_contra! he
  obtain ⟨T, hT⟩ := h 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (max T 1)
  let b (j : Fin m) := (k : ℤ) * q j
  let c (i : Fin n) := (k : ℤ) * p i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hq
  have hb : (k : ℝ) ≤ vecHeight b := by
    apply le_trans _ (height_ge b j)
    simp only [b, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by
      exact_mod_cast Int.one_le_abs (show q j ≠ 0 from hj))
  have h0 := hT b c ((le_max_left _ _).trans (hk.le.trans hb))
  have eh (i : Fin n) : error X b c i = 0 := by
    have e := he i
    unfold error at *
    simp only [b, c, Int.cast_mul, Int.cast_natCast, mul_left_comm (X i _) (k : ℝ),
      ← Finset.mul_sum, ← mul_sub, e, mul_zero]
  have hb' := lt_of_lt_of_le (zero_lt_one.trans ((le_max_right T 1).trans_lt hk)) hb
  have hh : ∏ i, |error X b c i| = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0,hn⟩) (by rw [eh, abs_zero])
  rw [hh, mul_zero] at h0
  exact (Real.rpow_pos_of_pos hb' _).not_ge h0

def boundedVectors (m : ℕ) (B : ℝ) : Set (Fin m → ℤ) :=
  Set.Icc (fun _ => -⌈B⌉) (fun _ => ⌈B⌉)

theorem mem_boundedVectors {B : ℝ} (h : ∀ j, |(q j : ℝ)| ≤ B) : q ∈ boundedVectors m B := by
  have h' (j : Fin m) : |q j| ≤ ⌈B⌉ := by exact_mod_cast (h j).trans (Int.le_ceil B)
  exact ⟨fun j => (abs_le.mp (h' j)).1, fun j => (abs_le.mp (h' j)).2⟩

theorem escape (hx : Nonresonant X) {u : ℕ → Fin m → ℤ} {v : ℕ → Fin n → ℤ}
    (hu : ∀ a, u a ≠ 0) (he : ∀ i, Tendsto (fun a => error X (u a) (v a) i) atTop (nhds 0)) :
    Tendsto (fun a => vecHeight (u a)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have he1 : ∀ᶠ a in atTop, ∀ i, |error X (u a) (v a) i| ≤ 1 :=
    eventually_all.mpr fun i => ((he i).abs.eventually (ge_mem_nhds (by simp)))
  have hesc : ∀ᶠ a in atTop, ∀ q ∈ boundedVectors m B, ∀ p ∈ boundedVectors n (numeratorCost X * B),
      u a ≠ q ∨ v a ≠ p := by
    rw [eventually_all_finite (show (boundedVectors m B).Finite from Set.finite_Icc _ _)]
    intro q _
    rw [eventually_all_finite (show (boundedVectors n (numeratorCost X * B)).Finite from
      Set.finite_Icc _ _)]
    intro p _
    by_cases hq : q = 0
    · exact .of_forall (fun a => Or.inl (hq.symm ▸ hu a))
    obtain ⟨i, hi⟩ := hx _ p hq
    filter_upwards [(he i).eventually_ne hi.symm] with a ha
    exact or_iff_not_imp_left.mpr (fun h h' => ha (by rw [not_not.mp h, h']))
  filter_upwards [hesc, he1] with a ha h1
  by_contra! hB
  have huB : u a ∈ boundedVectors m B :=
    mem_boundedVectors fun j => (height_ge _ j).trans hB.le
  have hvB : v a ∈ boundedVectors n (numeratorCost X * B) := by
    apply mem_boundedVectors
    intro i
    have hb := numerator_bound (hu a) i (h1 i)
    rw [out_empty] at hb
    exact ((le_max_right _ _).trans hb).trans (mul_le_mul_of_nonneg_left hB.le (cost_pos X).le)
  exact (ha _ huB _ hvB).elim (fun h => h rfl) (fun h => h rfl)

end OrbitProof.Approx
