module

public import OrbitProof.Estimates.Column

/-! # Costs along a sequence of evaluation points -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : IntermediateField ℚ ℂ} [NumberField F] {S : Marks F}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {m : ℕ} {N : ℕ → ℝ}

/-- It is enough to mark the finite places at which the common rational
integer is not a unit. Additional finite places are allowed. -/
theorem marksFor (F : IntermediateField ℚ ℂ) [NumberField F] {m : ℕ} (hm : 0 < m)
    (s : Finset (FinPlace F)) :
    ∃ S : Marks F, s ⊆ S.finite ∧ ∀ v ∉ S, v.abv (m : F) = 1 := by
  have h : {v : FinPlace F | v.abv (m : F) ≠ 1}.Finite :=
    Place.eventually_iff_fin.mp (Place.eventually_one (Nat.cast_ne_zero.mpr hm.ne'))
  let S : Marks F := ⟨s ∪ h.toFinset⟩
  refine ⟨S, subset_union_left, ?_⟩
  rintro (v|v) hv
  · exact False.elim (hv (S.mem_inf v))
  · by_contra hn
    exact hv ((S.mem_fin _).mpr (mem_union_right _ (h.mem_toFinset.mpr hn)))

/-- Charge only variables that cannot be treated as units at this index. -/
def auxCharge (m : ℕ) (x : F) : ℝ :=
  if IsAuxUnit m (x : ℂ) then 0 else height x

theorem auxCharge_cost (hm : ∀ v ∉ S, v.abv (m : F) = 1) (x : F) :
    ScalarCost S x (auxCharge m x) := by
  unfold auxCharge
  split
  next h => exact .of_unit S (fun hx => h.1 (by simp [hx])) (h.abv_eq_one hm)
  next => exact .of_height S le_rfl

theorem IsAux.charge {z : ℕ → F} (hz : IsAux m N (fun n => (z n : ℂ)))
    (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, auxCharge m (z n) ≤ ε * N n := by
  rcases hz with ⟨C, hd⟩ | hd
  · filter_upwards [hd, hN.eventually (eventually_ge_atTop 0)] with n hn hN'
    rw [auxCharge, ite_eq_left hn.1]
    exact mul_nonneg hε.le hN'
  · filter_upwards [hd ε hε, hN.eventually (eventually_ge_atTop 0)] with n hn hN'
    rw [absLogHeight_coe] at hn
    unfold auxCharge
    split
    · exact mul_nonneg hε.le hN'
    · exact hn

theorem IsAux.heightBound {z : ℕ → F} (hz : IsAux m N (fun n => (z n : ℂ)))
    (hN : Tendsto N atTop atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, height (z n) ≤ C * N n := by
  rcases hz with ⟨C, hd⟩ | hd
  · refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hd, hN.eventually (eventually_ge_atTop 0)] with n hn hN'
    rw [← absLogHeight_coe]
    exact hn.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN')
  · refine ⟨1, zero_le_one, ?_⟩
    simpa only [absLogHeight_coe] using hd 1 one_pos

/-- A single sequence of positive denominators gives both estimates,
with arbitrarily small slack after the auxiliary data are fixed. -/
theorem columnCost (hm : ∀ v ∉ S, v.abv (m : F) = 1)
    (hN : Tendsto N atTop atTop) {η : ℝ} (hη : 0 ≤ η)
    {y : ℕ → Y → F} {z : ℕ → Z → F}
    (hy : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n)
    (hz : ∀ j, IsAux m N (fun n => (z n j : ℂ))) (L P : ℕ) :
    ∃ D : ℕ → ℕ, (∀ n, 0 < D n) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      log (D n) ≤ (Module.finrank ℚ F * (Fintype.card Y : ℝ) * L * η + ε) * N n ∧
      ∀ a ∈ exponentBox Y Z L P, Away S ((D n : F) * biMon (y n) (z n) a) ∧
        marked S ((D n : F) * biMon (y n) (z n) a) ≤
          exp ((blockFactor F Y * L * η + ε) * N n) := by
  choose D hD h using fun n => jointCost L P
    (fun i => ScalarCost.of_height S (le_refl (height (y n i))))
    (fun j => auxCharge_cost hm (z n j))
  refine ⟨D, hD, ?_⟩
  intro ε hε
  let B := blockFactor F Z * P
  have hB : 0 ≤ B := mul_nonneg (blockFactor_pos _ _).le (Nat.cast_nonneg _)
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have he : B * δ ≤ ε := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by linarith : B + 1 ≠ 0))
  have hz' : ∀ᶠ n in atTop, ∀ j, auxCharge m (z n j) ≤ δ * N n :=
    eventually_all.mpr fun j => (hz j).charge hN hδ
  filter_upwards [hy, hz', hN.eventually (eventually_ge_atTop 0)] with n hy' hz'' hn
  simp only [absLogHeight_coe] at hy'
  obtain ⟨hlog, hc⟩ := h n _ _ (mul_nonneg hη hn) (mul_nonneg hδ.le hn) hy' hz''
  have he' : B * (δ * N n) ≤ ε * N n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he hn
  constructor
  · apply hlog.trans
    rw [add_mul, mul_assoc _ η]
    refine add_le_add le_rfl (le_trans ?_ he')
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ.le hn)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  · intro a ha
    refine ⟨(hc a ha).1, (hc a ha).2.trans (exp_le_exp.mpr ?_)⟩
    rw [add_mul, mul_assoc _ η]
    exact add_le_add le_rfl he'

/-- In contrast with the marked product, the projective height bound
may use the individual height bounds of all the auxiliary variables. -/
theorem biMon_heightBound (hN : Tendsto N atTop atTop) {η : ℝ} (hη : 0 ≤ η)
    {y : ℕ → Y → F} {z : ℕ → Z → F}
    (hy : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n)
    (hz : ∀ j, IsAux m N (fun n => (z n j : ℂ))) (L P : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ a ∈ exponentBox Y Z L P,
      height (biMon (y n) (z n) a) ≤ C * N n := by
  choose C hC h using fun j => (hz j).heightBound hN
  let B := ∑ j, C j
  have hB : 0 ≤ B := sum_nonneg fun j _ => hC j
  refine ⟨L * η + P * B, by positivity, ?_⟩
  filter_upwards [hy, eventually_all.mpr h, hN.eventually (eventually_ge_atTop 0)]
    with n hy' hz' hn
  intro a ha
  obtain ⟨ha₁, ha₂⟩ := mem_exponentBox.mp ha
  simp only [absLogHeight_coe] at hy'
  have hZ (j : Z) : height (z n j) ≤ B * N n :=
    (hz' j).trans <| mul_le_mul_of_nonneg_right
      (single_le_sum (f := C) (fun i _ => hC i) (mem_univ j)) hn
  rw [biMon, add_mul, mul_assoc _ η, mul_assoc _ B]
  exact (height_mul_le _ _).trans (add_le_add (blockHeight (mul_nonneg hη hn) hy' ha₁)
    (blockHeight (mul_nonneg hB hn) hZ ha₂))

/-- Multiplication by the common denominator does not increase the
projective height. This estimate applies to the weighted columns as
well as to the specialization with all integer factors equal to one. -/
theorem projHt_columns {J : Type} [Fintype J] {K : Type} [Field K] [NumberField K]
    {C B : ℝ} {N : ℕ → ℝ} {u a : ℕ → J → K} {D : ℕ → ℕ}
    (hD : ∀ n, 0 < D n)
    (hu : ∀ᶠ n in atTop, ∀ j, height (u n j) ≤ C * N n)
    (ha : ∀ᶠ n in atTop, ∀ j, height (a n j) ≤ B * N n) :
    ∀ᶠ n in atTop, projHt (fun j => (D n : K) * (a n j * u n j)) ≤
      Fintype.card J * (B + C) * N n := by
  filter_upwards [hu, ha] with n hun han
  let x := fun j => a n j * u n j
  change projHt ((D n : K) • x) ≤ _
  rw [projHt_smul (Nat.cast_ne_zero.mpr (hD n).ne'), projHt_eq_height,
    ← projectiveHeight_eq (Set.finite_range x)]
  apply (projectiveHeight_le_affineHeight _).trans
  apply (affineHeight_le_sum _).trans
  have h (j : J) : height (x j) ≤ B * N n + C * N n :=
    (height_mul_le _ _).trans (add_le_add (han j) (hun j))
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end OrbitProof
