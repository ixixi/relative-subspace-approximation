module

public import OrbitProof.Examples.RemainderR0
public import OrbitProof.Examples.Power
public import OrbitProof.Examples.Auxiliary
public import OrbitProof.Examples.BadShift
public import OrbitProof.Algebra.Full
public import OrbitProof.Matrix.ProductSpec

/-! Real embeddings of the remainder matrices and forms of the product bound. -/

@[expose] public noncomputable section

namespace OrbitProof

open Wr Approx

variable {Ω : IntermediateField k ℂ} {x : ℝ} {n m : ℕ}

def inComposite (hx : (x : ℂ) ∈ composite Ω) : composite Ω := ⟨x,hx⟩

theorem wronskian_R0 (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω) (hx' : (x : ℂ) ∉ orbitField)
    (U : Matrix (Fin n) (Fin m) orbitField) : R0 (shiftedRemainder (inComposite hx) U) :=
  shiftedRemainder_R0 _ (composite_transcendental (separation hΩ) hx hx') U

theorem remainder_embed (hx : (x : ℂ) ∈ composite Ω) (i : Fin n) (j : Fin m) :
    ((algebraMap (composite Ω) ℂ) (remainderMatrix n m (inComposite hx) i j)) =
      Complex.ofReal (remainderMatrix n m x i j) := by
  have h := congrArg (fun M => M i j) (remainder_map (algebraMap (composite Ω) ℂ)
    (inComposite hx) n m)
  have h' := congrArg (fun M => M i j) (remainder_map (algebraMap ℝ ℂ) x n m)
  exact h.trans h'.symm

theorem shifted_real (hx : (x : ℂ) ∈ composite Ω) (U : Matrix (Fin n) (Fin m) orbitField)
    (hU : ∀ i j, (U i j : ℂ).im = 0) (i : Fin n) (j : Fin m) :
    ((algebraMap (composite Ω) ℂ) (shiftedRemainder (inComposite hx) U i j)).im = 0 := by
  rw [shiftedRemainder, Matrix.add_apply, map_add, Complex.add_im, remainder_embed,
    Complex.ofReal_im, zero_add]
  exact hU i j

theorem shift_lower {F : Type} [Field F] {e : F →+* ℂ} {X : Matrix (Fin n) (Fin m) F}
    (h : ShiftBound e X) : Lower (X.map fun t => (e t).re) := by
  intro ε hε
  obtain ⟨T,_,ht⟩ := h 0 (by simp) ∅ (by simp) ε hε
  exact ⟨T,fun q p hq => by simpa [error] using ht q p hq⟩

theorem power_lower (hx : (x : ℂ) ∈ composite Ω) (d : ℕ)
    (h : ShiftBound (algebraMap (composite Ω) ℂ) (remainderMatrix 1 d (inComposite hx))) :
    Lower (powerMatrix x d) := by
  have he : (remainderMatrix 1 d (inComposite hx)).map
      (fun t => ((algebraMap (composite Ω) ℂ) t).re) = powerMatrix x d := by
    ext i j
    rw [Matrix.map_apply, remainder_embed, Complex.ofReal_re, powerRow]
    rfl
  rw [← he]
  exact shift_lower h

theorem shift_outside (hx : (x : ℂ) ∈ composite Ω)
    (h : ShiftBound (algebraMap (composite Ω) ℂ) (remainderMatrix 1 1 (inComposite hx))) :
    ∃ b : ℝ, (b : ℂ) ∉ composite Ω ∧ BadShift x b := by
  obtain ⟨b,hb⟩ := bad_shift x
  refine ⟨b,?_,hb⟩
  intro hF
  obtain ⟨T,_,ht⟩ := h (fun _ => inComposite hF) (fun _ => Complex.ofReal_im b) ∅
    (by simp) 1 zero_lt_one
  obtain ⟨q,p,hq,hB,he⟩ := hb T
  have hH : vecHeight (fun _ : Fin 1 => q) = (q : ℝ) := by
    simp [vecHeight, abs_of_pos (zero_lt_one.trans hq)]
  have h' := ht (fun _ => q) (fun _ => p) (by rwa [hH])
  have hb' : (algebraMap (composite Ω) ℂ) (inComposite hF) = (b : ℂ) := rfl
  simp only [Fintype.card_fin, Nat.cast_one, sub_self, Real.rpow_zero, Fin.prod_univ_one,
    Fin.sum_univ_one, Complex.ofReal_re, powerRow, Fin.val_zero, zero_add,
    pow_one, hb'] at h'
  exact he.not_ge h'

end OrbitProof
