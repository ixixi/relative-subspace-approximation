module

public import OrbitProof.Input.Height
public import OrbitProof.Orbit.Polynomial

/-!
# Applying an inverse embedding before evaluation

Each block is enlarged by the same finite Galois group. In particular,
the new first block is independent of the second block and its degree bound.
-/

@[expose] public noncomputable section

namespace OrbitProof

open NumberField Filter MvPolynomial
open OAI.NumberTheory.Transcendence.Arith

variable {K : IntermediateField ℚ ℂ} [NumberField K] {m : ℕ}

omit [NumberField K] in
theorem IsAuxUnit.conjugate (σ : K ≃ₐ[ℚ] K) {x : K} (hx : IsAuxUnit m (x : ℂ)) :
    IsAuxUnit m (σ x : ℂ) := by
  obtain ⟨h0, a, h, h'⟩ := hx
  have aux (t : K) (ht : IsIntegral ℤ ((m : ℂ)^a * t)) :
      IsIntegral ℤ ((m : ℂ)^a * (σ t : ℂ)) := by
    have hi : IsIntegral ℤ ((m : K)^a * t) := by
      apply (isIntegral_algebraMap_iff (B := ℂ)).mp
      simpa using ht
    simpa using (hi.map σ).map K.val
  refine ⟨by simpa using h0, a, aux x h, ?_⟩
  simpa using aux x⁻¹ (by simpa using h')

theorem absLogHeight_conjugate (σ : K ≃ₐ[ℚ] K) (x : K) :
    absLogHeight₁ (σ x : ℂ) = absLogHeight₁ (x : ℂ) := by
  rw [absLogHeight_coe, absLogHeight_coe]
  exact height_map σ x

theorem IsAux.conjugate (σ : K ≃ₐ[ℚ] K) {n : ℕ → ℝ} {z : ℕ → K}
    (h : IsAux m n (fun i => z i)) : IsAux m n (fun i => σ (z i)) := by
  rcases h with ⟨C, hc⟩ | h
  · left
    refine ⟨C, ?_⟩
    filter_upwards [hc] with i hi
    exact ⟨hi.1.conjugate σ, by rw [absLogHeight_conjugate]; exact hi.2⟩
  · right
    intro ε he
    simpa only [absLogHeight_conjugate] using h ε he

variable {Y Z : Type}

/-- Append all conjugates at once. -/
def allConjugates (y : Y → K) : ((K ≃ₐ[ℚ] K) × Y) → K :=
  fun t => t.1 (y t.2)

theorem allConjugates_height (y : Y → K) (C : ℝ) (h : ∀ i, absLogHeight₁ (y i : ℂ) ≤ C) :
    ∀ t, absLogHeight₁ (allConjugates y t : ℂ) ≤ C := by
  rintro ⟨σ, i⟩
  simpa only [allConjugates, absLogHeight_conjugate] using h i

theorem allConjugates_aux (z : ℕ → Z → K) {n : ℕ → ℝ}
    (h : ∀ j, IsAux m n (fun i => z i j)) :
    ∀ t, IsAux m n (fun i => allConjugates (z i) t) := by
  rintro ⟨σ, j⟩
  exact IsAux.conjugate σ (z := fun i => z i j) (h j)

omit [NumberField K]
def conjugatePoly (σ : K ≃ₐ[ℚ] K) (p : MvPolynomial (Y ⊕ Z) K) :
    MvPolynomial (((K ≃ₐ[ℚ] K) × Y) ⊕ ((K ≃ₐ[ℚ] K) × Z)) K :=
  transportPoly σ.toAlgHom.toRingHom (Prod.mk σ) (Prod.mk σ) p

theorem BiBound.conjugate {D U : ℕ} {p : MvPolynomial (Y ⊕ Z) K} (h : BiBound D U p)
    (σ : K ≃ₐ[ℚ] K) : BiBound D U (conjugatePoly σ p) :=
  h.transport _ (fun _ _ h' => (Prod.mk.inj h').2) (fun _ _ h' => (Prod.mk.inj h').2)

theorem eval_conjugatePoly (σ : K ≃ₐ[ℚ] K) (p : MvPolynomial (Y ⊕ Z) K)
    (y : Y → K) (z : Z → K) :
    eval (Sum.elim (allConjugates y) (allConjugates z)) (conjugatePoly σ p) =
      σ (eval (Sum.elim y z) p) :=
  eval_transportPoly σ.toAlgHom.toRingHom (Prod.mk σ) (Prod.mk σ) y z (allConjugates y)
    (allConjugates z) (fun _ => rfl) (fun _ => rfl) p

theorem inverse_embedding [IsGalois ℚ K] (v : K →+* ℂ) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ x, v (σ x) = (x : ℂ) := by
  let f : K →ₐ[ℚ] ℂ := v.toRatAlgHom
  let e := Normal.algHomEquivAut ℚ ℂ K
  refine ⟨(e f).symm, fun x => ?_⟩
  change f ((e f).symm x) = (x : ℂ)
  have H (t : K) : f t = (e f t : ℂ) := congrArg (fun g : K →ₐ[ℚ] ℂ => g t) (e.symm_apply_apply f).symm
  rw [H, AlgEquiv.apply_symm_apply]

theorem recover_eval [IsGalois ℚ K] (v : K →+* ℂ) :
    ∃ σ : K ≃ₐ[ℚ] K, ∀ (p : MvPolynomial (Y ⊕ Z) K) (y : Y → K) (z : Z → K),
      v (eval (Sum.elim (allConjugates y) (allConjugates z)) (conjugatePoly σ p)) =
        (eval (Sum.elim y z) p : ℂ) := by
  obtain ⟨σ, h⟩ := inverse_embedding v
  exact ⟨σ, fun p y z => by rw [eval_conjugatePoly, h]⟩

end OrbitProof
