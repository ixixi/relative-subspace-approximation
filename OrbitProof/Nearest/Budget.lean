module

public import OrbitProof.Nearest.Restriction

/-!
# W alone bounds the total excess of the error weights
-/

public section

namespace OrbitProof.Nearest

open Matrix Products Submodule Finset

variable {I J R D F T : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype D]
    [DecidableEq R] [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T}
    {w : I → ℝ}

omit [Fintype I] in
/-- Complete the coordinate part of the mixed basis before using W.
The extra coordinate terms are nonnegative. -/
theorem excess_le [DecidableEq D] {L : Matrix I D F} {C : Matrix D R ℝ} {t β : D → ℝ}
    (hw : WeightInequality χ ρ L w t β C) (hc : LinearIndependent ℝ C.col)
    (hb : ∀ d, β d ≤ t d)
    {P : Finset (I ⊕ D)} (hi : LinearIndepOn T (tests χ ρ L C) P)
    (hp : P.card = Fintype.card R) :
    ∑ i ∈ P.toLeft, (w i - 1) ≤ ∑ d ∈ P.toRight, β d := by
  obtain ⟨B, hB, -, -, h⟩ := mixed_budget hw hc hi hp
  have hsub : (∑ j ∈ P.toRight, (t j - β j)) ≤ ∑ j ∈ B, (t j - β j) :=
    sum_le_sum_of_subset_of_nonneg hB fun j _ _ => sub_nonneg.mpr (hb j)
  have hcard : (P.toLeft.card : ℝ) + P.toRight.card = Fintype.card R :=
    by exact_mod_cast card_toLeft_add_card_toRight.trans hp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h ⊢
  rw [sum_sub_distrib] at hsub
  linarith

variable [DecidableEq I] [DecidableEq J] {X : Matrix I J F}
    {C : Matrix (J ⊕ I) R ℝ} {t β : J ⊕ I → ℝ}

/-- If the error rows span, each nonzero error row is in a basis of
error rows. As all weights are at least one, each such row has weight one. -/
theorem small_plane (hw : WeightInequality χ ρ (fromCols X (-1)) w t β C)
    (hc : LinearIndependent ℝ C.col) (hX : AllRanks χ ρ X)
    (hn : ∃ j r, C (.inl j) r ≠ 0)
    (hb : ∀ d, β d ≤ t d) (hw' : ∀ i, 1 ≤ w i)
    (h : Fintype.card R ≤ Fintype.card I) (i : I) : w i ≤ 1 := by
  obtain ⟨j, r, hj⟩ := hn
  let v := tests χ ρ (fromCols X (-1 : Matrix I I F)) C
  let E : Finset (I ⊕ (J ⊕ I)) := univ.disjSum ∅
  have he : (E : Set (I ⊕ (J ⊕ I))) = Set.range Sum.inl := by
    ext x
    cases x <;> simp [E]
  have hspan : span T (v '' (E : Set (I ⊕ (J ⊕ I)))) = ⊤ := by
    rw [he, ← Set.range_comp]
    apply Submodule.eq_top_of_finrank_eq
    change Module.finrank T (span T (Set.range
      ((fromCols X (-1 : Matrix I I F)).map χ * C.map (onReal ρ)).row)) = _
    rw [← rank_eq_finrank_span_row, Module.finrank_pi]
    exact (hX.1 C hc).trans (min_eq_left h)
  have hli : LinearIndepOn T v (({Sum.inl i} : Finset (I ⊕ (J ⊕ I))) : Set _) := by
    rw [coe_singleton, linearIndepOn_singleton_iff]
    exact row_nonzero hX hj i
  obtain ⟨P, hP, hPE, hi, hs⟩ := extend_rows v _ E hli (by simp [E])
  have hcard := card_basis hi (hs.trans hspan)
  have hwP := excess_le hw hc hb hi hcard
  have hpr : P.toRight = ∅ := eq_empty_iff_forall_notMem.mpr fun d hd =>
    by simpa [E] using hPE (mem_toRight.mp hd)
  rw [hpr, sum_empty] at hwP
  have hpi : i ∈ P.toLeft := mem_toLeft.mpr (hP (mem_singleton_self _))
  exact sub_nonpos.mp <| le_trans
    (single_le_sum (f := fun k => w k - 1) (fun k _ => sub_nonneg.mpr (hw' k)) hpi) hwP

/-- When the rows are independent, complete them using only denominator
coordinates. In particular the budget need not charge any numerator. -/
theorem large_plane (hw : WeightInequality χ ρ (fromCols X (-1)) w t β C)
    (hc : LinearIndependent ℝ C.col) (hX : AllRanks χ ρ X)
    (hb : ∀ d, 0 ≤ β d ∧ β d ≤ t d)
    (h : Fintype.card I ≤ Fintype.card R) :
    ∑ i, (w i - 1) ≤ ∑ d ∈ qSet J I, β d := by
  let v := tests χ ρ (fromCols X (-1 : Matrix I I F)) C
  let E : Finset (I ⊕ (J ⊕ I)) := univ.disjSum ∅
  have he : (E : Set (I ⊕ (J ⊕ I))) = Set.range Sum.inl := by
    ext x
    cases x <;> simp [E]
  have hli : LinearIndepOn T v E := by
    rw [he, linearIndepOn_range_iff Sum.inl_injective]
    exact (rank_eq_rows _).mp ((hX.1 C hc).trans (min_eq_right h))
  obtain ⟨P, hP, hPE, hi, hs⟩ := extend_rows v E (univ.disjSum (qSet J I)) hli
    (disjSum_mono (Subset.refl _) (empty_subset _))
  have hcard := card_basis hi (hs.trans (error_q_span χ ρ X hc))
  have hwP := excess_le hw hc (fun d => (hb d).2) hi hcard
  have hpl : P.toLeft = univ :=
    eq_univ_iff_forall.mpr fun i => mem_toLeft.mpr (hP (by simp [E]))
  have hpr : P.toRight ⊆ qSet J I := fun _ hd =>
    inr_mem_disjSum.mp (hPE (mem_toRight.mp hd))
  rw [hpl] at hwP
  exact hwP.trans (sum_le_sum_of_subset_of_nonneg hpr fun j _ _ => (hb j).1)

theorem plane_bound (hw : WeightInequality χ ρ (fromCols X (-1)) w t β C)
    (hc : LinearIndependent ℝ C.col) (hX : AllRanks χ ρ X)
    (hn : ∃ j r, C (.inl j) r ≠ 0)
    (hb : ∀ d, 0 ≤ β d ∧ β d ≤ t d) (hw' : ∀ i, 1 ≤ w i) :
    ∑ i, (w i - 1) ≤ ∑ d ∈ qSet J I, β d := by
  rcases le_total (Fintype.card R) (Fintype.card I) with h|h
  · exact le_trans (sum_nonpos fun i _ => sub_nonpos.mpr
      (small_plane hw hc hX hn (fun d => (hb d).2) hw' h i))
      (sum_nonneg fun d _ => (hb d).1)
  · exact large_plane hw hc hX hb h

end OrbitProof.Nearest
