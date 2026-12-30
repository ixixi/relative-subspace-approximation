module

public import OrbitProof.Matrix.Bases

/-! # Equivalence with the rank and coordinate-basis formulations -/

@[expose] public noncomputable section
namespace OrbitProof

open Products Matrix Finset Module Submodule
open scoped Classical

variable {D I R F T : Type} [Fintype D] [Fintype I] [Fintype R]
    [DecidableEq D] [DecidableEq R] [Field F] [Field T]

/-- The matrix of every positive test, including positive coordinate rows. -/
def positiveRows (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (w : I → ℝ) (t : D → ℝ) (C : Matrix D R ℝ) :
    Matrix {i : I ⊕ D // 0 < rowWeight w t i} R T :=
  Matrix.of fun i => tests χ ρ L C i.1

theorem positiveRankLoss_iff (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (w : I → ℝ) (t : D → ℝ) (C : Matrix D R ℝ) :
    PositiveRankLoss χ ρ L w t C ↔ (positiveRows χ ρ L w t C).rank < Fintype.card R := by
  let v := tests χ ρ L C
  let s := univ.filter (fun i => 0 < rowWeight w t i)
  have he : Set.range (positiveRows χ ρ L w t C).row = v '' (s : Set (I ⊕ D)) := by
    ext y
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, (mem_filter.mp hi).2⟩, rfl⟩
  rw [rank_eq_finrank_span_row, he]
  constructor
  · intro h
    obtain ⟨u, hsub, hi, hspan⟩ := basis_rows v s
    rw [← hspan, ← card_rows hi]
    have hu : u.card ≤ Fintype.card R := by
      rw [card_rows hi, ← finrank_pi (R := T)]
      exact Submodule.finrank_le _
    apply lt_of_le_of_ne hu
    intro hu'
    obtain ⟨f, hf, hmem, _⟩ := family_of_set hi hu'
    obtain ⟨r, hr⟩ := h f ((tests_det f).mpr hf)
    exact hr.not_gt (mem_filter.mp (hsub (hmem r))).2
  · intro h f hf
    by_contra! hn
    have hi : LinearIndependent T (v ∘ f) := (tests_det f).mp hf
    have hs : Set.range (v ∘ f) ⊆ v '' (s : Set (I ⊕ D)) := by
      rintro _ ⟨r, rfl⟩
      exact ⟨f r, mem_filter.mpr ⟨mem_univ _, hn r⟩, rfl⟩
    have hu := Submodule.finrank_mono (span_mono (R := T) hs)
    rw [finrank_span_eq_card hi] at hu
    exact h.not_ge hu

omit [Fintype D] [DecidableEq D] in
/-- Testing a coordinate minor over the real field is equivalent to
testing the same minor over the formal field. -/
theorem coordinateBasis_iff (ρ : ℂ →+* T) (C : Matrix D R ℝ) (B : R ↪ D) :
    (C.submatrix B id).det ≠ 0 ↔ ((C.map (onReal ρ)).submatrix B id).det ≠ 0 := by
  change _ ↔ ((onReal ρ).mapMatrix (C.submatrix B id)).det ≠ 0
  rw [← RingHom.map_det, map_ne_zero_iff _ (onReal ρ).injective]

/-- Both bases are tested over the same field, and rank loss refers to
all positive rows on this very witness. -/
theorem WeightBound.rankForm {e : F →+* ℂ} {χ : F →+* T} {ρ : ℂ →+* T}
    (h : WeightBound e χ ρ) {S : Finset ℕ}
    {a : ℕ → D → ℤ} {a₀ : D → ℝ} {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ}
    (hx : WeightData e S a a₀ L w t β) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J) (C : Matrix D J ℝ),
      LimitPlane a a₀ C ∧
      (∀ f : J ↪ I ⊕ D, (restrictedRows χ ρ L C f).det ≠ 0 →
        ∀ B : J ↪ D, ((C.map (onReal ρ)).submatrix B id).det ≠ 0 →
          (∑ j, rowWeight w t (f j)) + (∑ j, (t (B j) - β (B j))) ≤ (Fintype.card J : ℝ)) ∧
      (positiveRows χ ρ L w t C).rank < Fintype.card J := by
  obtain ⟨J,_,_,_,C,hc,hw,hp⟩ := h hx
  exact ⟨J,inferInstance,inferInstance,inferInstance,C,hc,
    fun f hf B hB => hw f hf B ((coordinateBasis_iff ρ C B).mpr hB),
    (positiveRankLoss_iff χ ρ L w t C).mp hp⟩

end OrbitProof
