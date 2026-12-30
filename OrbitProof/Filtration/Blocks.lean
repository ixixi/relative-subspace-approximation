module

public import OrbitProof.Filtration.Chart
public import OrbitProof.Filtration.Lift

/-! The clearing minor is used only in the upper dimension calculation. -/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Module Submodule Finset

variable {Y Z I R D M K : Type} [Fintype Y] [Fintype Z] [Fintype I] [Fintype R]
  [Fintype D] [Field K] [Field M] [Algebra K M] {y : Y → M} {z : Z → M}
  {L P l p : ℕ}

theorem biSpan_prod {J : Type} (s : Finset J) (f : J → M)
    (h : ∀ j ∈ s, f j ∈ biSpan K y z l p) :
    ∏ j ∈ s, f j ∈ biSpan K y z (s.card*l) (s.card*p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using biSpan_one K y z 0 0
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.succ_mul, mul_comm (f i)]
    exact biSpan_mul K (ih (fun j hj ↦ h _ (mem_insert_of_mem hj))) (h i (mem_insert_self ..))

theorem biSpan_det [DecidableEq I] (H : Matrix I I M)
    (h : ∀ i j, H i j ∈ biSpan K y z l p) :
    H.det ∈ biSpan K y z (Fintype.card I*l) (Fintype.card I*p) := by
  rw [det_apply]
  apply Submodule.sum_mem
  intro σ _
  have hu := biSpan_prod univ (fun i ↦ H (σ i) i) (fun i _ ↦ h _ _)
  rw [card_univ] at hu
  exact zsmul_mem hu (Equiv.Perm.sign σ : ℤ)

variable [DecidableEq I] [DecidableEq R] {W : Matrix I D M} {e : R ⊕ I ≃ D}

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem cramer_minor (W : Matrix I D M) (e : R ⊕ I ≃ D) (i : I) (j : D) :
    (pivotMinor W e).cramer (W.col j) i =
      (W.submatrix id (Function.update (depRows e) i j)).det := by
  rw [cramer_apply]
  congr 1
  ext a b
  by_cases h : b = i <;> simp [pivotMinor, Function.update, h]

omit [Fintype D] [Fintype R] in
theorem cleared_entry (h : (pivotMinor W e).det ≠ 0)
    (hw : ∀ i j, W i j ∈ biSpan K y z l p) (j : D) (r : R) :
    (pivotMinor W e).det * kernelChart W e j r ∈
      biSpan K y z (Fintype.card I*l) (Fintype.card I*p) := by
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | inl a =>
    rw [show e (.inl a) = freeRows e a from rfl, kernelChart_free, one_apply]
    by_cases ha : a = r
    · rw [ite_eq_left ha, mul_one]
      exact biSpan_det _ fun _ _ ↦ hw _ _
    · simp [ha]
  | inr i =>
    rw [show e (.inr i) = depRows e i from rfl, kernelChart_dep, mul_neg,
      mul_inv_cancel_left₀ h, cramer_minor]
    exact Submodule.neg_mem _ (biSpan_det _ fun _ _ ↦ hw _ _)

/-- Clearing the complementary minor increases each degree bound by exactly
the corresponding bound for a determinant of low-stage rows. -/
theorem cleared_blocks {a : D → M} (ha : W *ᵥ a = 0)
    (h : (pivotMinor W e).det ≠ 0) (hw : ∀ i j, W i j ∈ biSpan K y z l p)
    {x : M} (hx : x ∈ blockSpace a (biSpan K y z L P)) :
    (pivotMinor W e).det * x ∈ blockSpace (a ∘ freeRows e)
      (biSpan K y z (L+Fintype.card I*l) (P+Fintype.card I*p)) := by
  obtain ⟨w,rfl⟩ := hx
  change _ * (∑ j, (w j : M) * a j) ∈ _
  rw [mul_sum]
  apply Submodule.sum_mem
  intro j _
  have hr := congrFun (kernelChart_reconstruct W e h ha) j
  rw [← hr, mulVec_apply_eq_sum, mul_sum, mul_sum]
  apply Submodule.sum_mem
  intro r _
  convert block_mem (a ∘ freeRows e) r (biSpan_mul K (w j).property
    (cleared_entry h hw j r)) using 1
  ring

theorem block_upper {a : D → M} (ha : W *ᵥ a = 0)
    (h : (pivotMinor W e).det ≠ 0) (hw : ∀ i j, W i j ∈ biSpan K y z l p) (L P : ℕ) :
    finrank K (blockSpace a (biSpan K y z L P)) ≤
      Fintype.card R * finrank K (biSpan K y z (L+Fintype.card I*l) (P+Fintype.card I*p)) := by
  let A := biSpan K y z L P
  let B := biSpan K y z (L+Fintype.card I*l) (P+Fintype.card I*p)
  let f := (LinearMap.mul K M (pivotMinor W e).det).comp (blockSpace a A).subtype
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (mul_left_cancel₀ h he)
  have hs : LinearMap.range f ≤ blockSpace (a ∘ freeRows e) B := by
    rintro _ ⟨w,rfl⟩
    exact cleared_blocks ha h hw w.property
  have he := (Submodule.finrank_mono hs).trans
    (LinearMap.finrank_range_le (blockSum (a ∘ freeRows e) B))
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype] at he
  simpa using he

theorem blocks {a : D → M} (h : (pivotMinor W e).det ≠ 0)
    (hw : ∀ i, W.row i ∈ relations a (biSpan K y z l p))
    (hs : span M (Set.range W.row) = relationSpan a (biSpan K y z L P))
    (hc : Fintype.card I ≤ Fintype.card D)
    {b c : ℕ} (hb : b ≤ L) (hc' : c ≤ P) {δ : ℝ}
    (hg : (finrank K (biSpan K y z (L+Fintype.card D*l) (P+Fintype.card D*p)) : ℝ) ≤
      (1+δ) * finrank K (biSpan K y z b c)) :
    let A := biSpan K y z L P
    let m := finrank K (biSpan K y z b c)
    let r := Fintype.card R
    let ℓ := finrank K (blockSpace a A)
    r*m ≤ r*finrank K A ∧ r*finrank K A ≤ ℓ ∧
      (ℓ : ℝ) ≤ (1+δ)*r*m ∧
      ∀ B : R → D, IsUnit ((kernelChart W e).submatrix B id) →
        Function.Injective (blockSum (a ∘ B) A) := by
  have ha : W *ᵥ a = 0 := funext fun i ↦ (hw i).2
  have hker (i) : (kernelChart W e).col i ∈ commonKernel (relationSpan a (biSpan K y z L P)) := by
    rw [← hs, commonKernel_matrix]
    exact kernelChart_eq W e h i
  have hr := kernelChart_reconstruct W e h ha
  refine ⟨Nat.mul_le_mul_left _ (Submodule.finrank_mono (biSpan_mono K y z hb hc')),
    block_lower hker hr (freeRows e) (by rw [kernelChart_id]; exact isUnit_one),
    ?_, fun B hB ↦ block_injective hker hr B hB⟩
  have h₁ := block_upper ha h (fun i j ↦ (hw i).1 j) L P
  have h₂ := Submodule.finrank_mono (biSpan_mono K y z
    (Nat.add_le_add_left (Nat.mul_le_mul_right l hc) L)
    (Nat.add_le_add_left (Nat.mul_le_mul_right p hc) P))
  have h₃ := h₁.trans (Nat.mul_le_mul_left _ h₂)
  refine le_trans (Nat.cast_le (α := ℝ) |>.mpr h₃) ?_
  rw [Nat.cast_mul, mul_comm (1+δ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

end OrbitProof
