module

public import OrbitProof.Filtration.Growth

/-! The plateau concerns the full relation span over the moving field. -/

@[expose] public noncomputable section

namespace OrbitProof

open Module Submodule Matrix

variable {D K M : Type} [Fintype D] [Field K] [Field M] [Algebra K M]

def relations (a : D → M) (A : Submodule K M) : Set (D → M) :=
  {w | (∀ j, w j ∈ A) ∧ w ⬝ᵥ a = 0}

def relationSpan (a : D → M) (A : Submodule K M) : Submodule M (D → M) :=
  span M (relations a A)

def commonKernel (U : Submodule M (D → M)) : Submodule M (D → M) where
  carrier := {v | ∀ w ∈ U, w ⬝ᵥ v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w hw
    rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  smul_mem' := by
    intro c x hx w hw
    rw [dotProduct_smul, hx w hw, smul_zero]

theorem commonKernel_span {s : Set (D → M)} {v : D → M} :
    v ∈ commonKernel (span M s) ↔ ∀ w ∈ s, w ⬝ᵥ v = 0 := by
  constructor
  · exact fun h w hw ↦ h w (subset_span hw)
  intro h w hw
  induction hw using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
  | smul _ _ _ h => rw [smul_dotProduct, h, smul_zero]

theorem point_mem (a : D → M) (A : Submodule K M) :
    a ∈ commonKernel (relationSpan a A) :=
  commonKernel_span.mpr fun _ h ↦ h.2

theorem relationSpan_mono (a : D → M) {A B : Submodule K M} (h : A ≤ B) :
    relationSpan a A ≤ relationSpan a B :=
  span_mono fun _ hw ↦ ⟨fun j ↦ h (hw.1 j), hw.2⟩

theorem relationSpan_lt {a : D → M} (ha : a ≠ 0) (A : Submodule K M) :
    finrank M (relationSpan a A) < Fintype.card D := by
  classical
  have h : relationSpan a A < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    apply ha
    funext i
    have h' := point_mem a A (Pi.single i 1) (htop.symm ▸ mem_top)
    simpa using h'
  simpa using finrank_lt_finrank_of_lt h

/-- The two low- and high-degree row spaces need only coincide after
extending the span to the moving field. -/
theorem plateau {a : D → M} (ha : a ≠ 0) (A : ℕ → Submodule K M) (hm : Monotone A) :
    ∃ i < Fintype.card D, relationSpan a (A i) = relationSpan a (A (i+1)) ∧
      commonKernel (relationSpan a (A i)) = commonKernel (relationSpan a (A (i+1))) := by
  by_contra! h
  have step (i) (hi : i < Fintype.card D) :
      relationSpan a (A i) < relationSpan a (A (i+1)) :=
    lt_of_le_of_ne (relationSpan_mono a (hm (Nat.le_succ i)))
      (fun he ↦ h i hi he (congrArg commonKernel he))
  have lower (i) (hi : i ≤ Fintype.card D) : i ≤ finrank M (relationSpan a (A i)) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (step n hi))
  exact (relationSpan_lt ha _).not_ge (lower _ le_rfl)

theorem plateau_stages {a : D → M} (ha : a ≠ 0)
    {Y Z : Type} [Fintype Y] [Fintype Z] (y : Y → M) (z : Z → M)
    {b c : ℕ} {δ : ℝ}
    (p : DegreeStages (Fintype.card Y) b (Fintype.card D) δ)
    (q : DegreeStages (Fintype.card Z) c (Fintype.card D) δ) :
    ∃ i < Fintype.card D,
      relationSpan a (biSpan K y z (p.low i) (q.low i)) =
      relationSpan a (biSpan K y z (p.low (i+1)) (q.low (i+1))) := by
  obtain ⟨i,hi,h,-⟩ := plateau ha (fun j ↦ biSpan K y z (p.low j) (q.low j))
    (fun _ _ h ↦ biSpan_mono K y z (p.monotone h) (q.monotone h))
  exact ⟨i,hi,h⟩

/-- A spanning matrix of rows from the low stage, without increasing degrees. -/
theorem relation_rows (a : D → M) (A : Submodule K M) :
    ∃ W : Matrix (Fin (finrank M (relationSpan a A))) D M,
      (∀ i, W.row i ∈ relations a A) ∧ LinearIndependent M W.row ∧
      span M (Set.range W.row) = relationSpan a A := by
  classical
  obtain ⟨s,hs,hspan,hli⟩ := exists_linearIndependent M (relations a A)
  let : Finite s := hli.finite
  let : Fintype s := Fintype.ofFinite _
  have he : Fintype.card s = finrank M (relationSpan a A) := by
    rw [relationSpan, ← hspan, ← finrank_span_eq_card hli,
      show Set.range (Subtype.val : s → D → M) = s by ext; simp]
  let e := (Fintype.equivFinOfCardEq he).symm
  let W := Matrix.of fun i ↦ (e i).val
  refine ⟨W, fun i ↦ hs (e i).property, hli.comp e e.injective, ?_⟩
  have hr : Set.range W.row = s := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [hr]; exact hspan

theorem commonKernel_matrix {I : Type} (W : Matrix I D M) {v : D → M} :
    v ∈ commonKernel (span M (Set.range W.row)) ↔ W *ᵥ v = 0 := by
  rw [commonKernel_span, Set.forall_mem_range]
  exact funext_iff.symm

end OrbitProof
