module

public import OrbitProof.Nearest.Budget
public import OrbitProof.Nearest.Scale

/-!
# The homogeneous nearest-integer inequality from W alone
-/

public section

namespace OrbitProof

open Products Nearest Matrix Finset Filter Real

variable {I J F T : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T}
    {e : F →+* ℂ} {X : Matrix I J F}

theorem nearest (hw : WeakWeightBound e χ ρ) (hr : AllRanks χ ρ X)
    (hx : ∀ i j, (e (X i j)).im = 0) : NearestBound e X := by
  classical
  intro S hS ε hε
  by_contra! h
  let c := constant e X
  have hc : 1 ≤ c := constant_ge e X
  choose q hq hv using fun n : ℕ => h (max (n : ℝ) c) (hc.trans (le_max_right _ _))
  let a n := point e X (q n)
  let L : Matrix I (J ⊕ I) F := fromCols X (-1)
  let δ := min ε 1 / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := by unfold δ; linarith [min_le_right ε (1 : ℝ)]
  have hc' n : c ≤ vecHeight (q n) := (le_max_right _ _).trans (hq n)
  have hq' n : 1 ≤ vecHeight (q n) := hc.trans (hc' n)
  have hA : Tendsto (fun n => vecHeight (a n)) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro n
    exact ((le_max_left _ _).trans (hq n)).trans (point_lower e X (q n))
  have hm : ∀ᶠ n in atTop, ∃ j ∈ qSet J I,
      c⁻¹ ≤ |(a n j : ℝ) / vecHeight (a n)| :=
    .of_forall fun n => large_coordinate e X (hq' n)
  have hE : ∀ᶠ n in atTop, ∀ i, err e L (a n) i ≤ vecHeight (a n) ^ (1-(1 : ℝ)) := by
    refine .of_forall fun n i => ?_
    simp only [L, a, point_error hx, sub_self, rpow_zero]
    exact (abs_sub_round _).trans (by norm_num)
  have hV : ∀ᶠ n in atTop, (∏ j ∈ qSet J I, out S (a n j)) * (∏ i, err e L (a n) i) <
      vecHeight (a n) ^ ((Fintype.card I : ℝ) * (1-1) - δ) := by
    refine .of_forall fun n => ?_
    rw [sub_self, mul_zero, zero_sub]
    refine lt_of_lt_of_le ?_ (scale_power hε (hq' n) (hc' n) (point_lower e X _)
      (point_upper e X (hq' n)))
    simp only [L, a, qSet, prod_disjSum, prod_empty, mul_one, point_error hx]
    exact hv n
  obtain ⟨φ, a₀, w, t, β, -, hdata, hcoord, hw', hsum⟩ :=
    extract hS (qSet J I) hd hd' zero_le_one le_rfl le_rfl
      (inv_pos.mpr (zero_lt_one.trans_le hc)) hA hm hE hV
  obtain ⟨R, _, _, _, C, hp, hW⟩ := hw hdata
  have hn : ∃ j r, C (.inl j) r ≠ 0 := by
    obtain ⟨j, hj, hne⟩ := hcoord
    obtain ⟨v, hv⟩ := hp.contains
    cases j with
    | inr i => simp [qSet] at hj
    | inl j =>
      by_contra! hzero
      apply hne
      rw [← hv, mulVec, dotProduct]
      simp [hzero]
  exact hsum.not_ge (plane_bound hW hp.independent hr hn
    (fun d => ⟨(hdata.bounds d).1, (hdata.bounds d).2.1⟩) hw')

end OrbitProof
