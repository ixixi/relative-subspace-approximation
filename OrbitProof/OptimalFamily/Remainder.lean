module

public import OrbitProof.OptimalFamily.Columns
public import OrbitProof.Examples.Argument
public import OrbitProof.Examples.Numerical

/-! Enlarging the remainder matrix supplies both the principal and the
auxiliary columns for simultaneous sharpness, in arbitrary dimensions. -/

@[expose] public noncomputable section

namespace OrbitProof

open OAI.NumberTheory.Transcendence

variable {Ω : IntermediateField k ℂ} {x : ℝ} {n m k₀ : ℕ}

/-- The first block contains the principal columns, in their original order.
The second block contains the next columns of the same remainder matrix. -/
def familyRemainder (hx : (x : ℂ) ∈ composite Ω)
    (U : Matrix (Fin n) (Fin (m + k₀)) orbitField) :
    Matrix (Fin n) (Fin m ⊕ Fin k₀) (composite Ω) :=
  (shiftedRemainder (inComposite hx) U).submatrix id finSumFinEquiv

theorem familyRemainder_R0 (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) (U : Matrix (Fin n) (Fin (m + k₀)) orbitField) :
    R0 (familyRemainder hx U) :=
  (wronskian_R0 hΩ hx hx' U).columns finSumFinEquiv finSumFinEquiv.injective

theorem familyRemainder_real (hx : (x : ℂ) ∈ composite Ω)
    (U : Matrix (Fin n) (Fin (m + k₀)) orbitField)
    (hU : ∀ i j, (U i j : ℂ).im = 0) (i : Fin n) (j : Fin m ⊕ Fin k₀) :
    (familyRemainder hx U i j : ℂ).im = 0 :=
  shifted_real hx U hU i (finSumFinEquiv j)

/-- In particular, one concrete matrix in every size satisfies the test on
the full set of columns, and the uniform bound on the principal block. -/
theorem explicitFamily (n m k₀ : ℕ) :
    let A := familyRemainder (n := n) (m := m) (k₀ := k₀) explicit_mem 0
    (∀ i j, (A i j : ℂ).im = 0) ∧ R0 A ∧
      R0 (A.submatrix id Sum.inl) ∧
      ParameterBound (composite Curves.periodField).val.toRingHom
        (A.submatrix id Sum.inl) := by
  intro A
  have h : R0 A := familyRemainder_R0 periodST explicit_mem explicit_outside _
  have hx : ∀ i j, (A i j : ℂ).im = 0 :=
    familyRemainder_real explicit_mem 0 (by simp)
  refine ⟨hx, h, h.columns _ Sum.inl_injective, ?_⟩
  exact ((h.fr (separation periodST)).columns _ Sum.inl_injective).parameters
    periodST (fun i j => hx i (.inl j))

end OrbitProof
