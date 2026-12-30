module

public import OrbitProof.Orbit.Basic

/-! Separate degrees under operations, extension of scalars and relabelling. -/

@[expose] public noncomputable section

namespace OrbitProof

open MvPolynomial
open scoped Pointwise

variable {Y Z Y' Z' K L : Type} [CommSemiring K] [CommSemiring L]
    {p q : MvPolynomial (Y ⊕ Z) K} {D U D' U' : ℕ}

private theorem weight_mul {X : Type} (w : X → ℕ) (p q : MvPolynomial X K) :
    weightedTotalDegree w (p*q) ≤ weightedTotalDegree w p + weightedTotalDegree w q := by
  classical
  apply Finset.sup_le
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (le_weightedTotalDegree w hb) (le_weightedTotalDegree w hc)

private theorem weight_add {X : Type} (w : X → ℕ) {p q : MvPolynomial X K}
    (hp : weightedTotalDegree w p ≤ D) (hq : weightedTotalDegree w q ≤ D) :
    weightedTotalDegree w (p+q) ≤ D := by
  classical
  apply Finset.sup_le
  intro a ha
  exact (Finset.mem_union.mp (support_add ha)).elim
    (fun h => (le_weightedTotalDegree w h).trans hp)
    (fun h => (le_weightedTotalDegree w h).trans hq)

theorem BiBound.mono (hp : BiBound D U p) (hD : D ≤ D') (hU : U ≤ U') :
    BiBound D' U' p := ⟨hp.1.trans hD, hp.2.trans hU⟩

theorem BiBound.mul (hp : BiBound D U p) (hq : BiBound D' U' q) :
    BiBound (D+D') (U+U') (p*q) :=
  ⟨(weight_mul _ _ _).trans (Nat.add_le_add hp.1 hq.1),
   (weight_mul _ _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem BiBound.add (hp : BiBound D U p) (hq : BiBound D U q) :
    BiBound D U (p+q) := ⟨weight_add _ hp.1 hq.1, weight_add _ hp.2 hq.2⟩

theorem BiBound.neg {R : Type} [CommRing R] {f : MvPolynomial (Y ⊕ Z) R}
    (h : BiBound D U f) : BiBound D U (-f) := by
  simpa only [BiBound, weightedTotalDegree, support_neg] using h

theorem BiBound.const (x : K) : BiBound D U (C x : MvPolynomial (Y ⊕ Z) K) := by
  classical
  by_cases hx : x = 0 <;> simp [BiBound, weightedTotalDegree, support_C, hx]

theorem BiBound.one : BiBound D U (1 : MvPolynomial (Y ⊕ Z) K) := by
  simpa only [map_one] using (BiBound.const (D := D) (U := U) (Y := Y) (Z := Z) (1 : K))

theorem BiBound.left [Nontrivial K] (i : Y) :
    BiBound 1 0 (X (.inl i) : MvPolynomial (Y ⊕ Z) K) := by
  simp [BiBound, weightedTotalDegree, support_X, Finsupp.weight_single]

theorem BiBound.right [Nontrivial K] (j : Z) :
    BiBound 0 1 (X (.inr j) : MvPolynomial (Y ⊕ Z) K) := by
  simp [BiBound, weightedTotalDegree, support_X, Finsupp.weight_single]

/-- Map the coefficients and place each block of variables in a larger block. -/
def transportPoly (f : K →+* L) (a : Y → Y') (b : Z → Z') (p : MvPolynomial (Y ⊕ Z) K) :
    MvPolynomial (Y' ⊕ Z') L := rename (Sum.map a b) (MvPolynomial.map f p)

theorem BiBound.transport (hp : BiBound D U p) (f : K →+* L)
    {a : Y → Y'} {b : Z → Z'} (ha : Function.Injective a) (hb : Function.Injective b) :
    BiBound D U (transportPoly f a b p) := by
  have e : Function.Injective (Sum.map a b) := by
    rintro (y|z) (y'|z') <;> simp [ha.eq_iff, hb.eq_iff]
  have eq (i j : ℕ) :
      (Sum.elim (fun _ : Y' => i) (fun _ : Z' => j)) ∘ Sum.map a b =
        Sum.elim (fun _ => i) (fun _ => j) := by
    funext x
    cases x <;> rfl
  simp only [BiBound, transportPoly, weightedTotalDegree_rename_of_injective e, eq]
  exact ⟨Finset.sup_le fun _ h => (le_weightedTotalDegree _ (support_map_subset f p h)).trans hp.1,
    Finset.sup_le fun _ h => (le_weightedTotalDegree _ (support_map_subset f p h)).trans hp.2⟩

theorem eval_transportPoly (f : K →+* L) (a : Y → Y') (b : Z → Z')
    (y : Y → K) (z : Z → K) (y' : Y' → L) (z' : Z' → L)
    (ha : ∀ i, y' (a i) = f (y i)) (hb : ∀ j, z' (b j) = f (z j))
    (p : MvPolynomial (Y ⊕ Z) K) :
    eval (Sum.elim y' z') (transportPoly f a b p) = f (eval (Sum.elim y z) p) := by
  have h : Sum.elim y' z' ∘ Sum.map a b = f ∘ Sum.elim y z := by
    funext x
    cases x
    · exact ha _
    · exact hb _
  rw [transportPoly, eval_rename, h, eval_map, eval₂_comp]

end OrbitProof
