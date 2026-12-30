module

public import OrbitProof.Filtration.Bidegree
public import OrbitProof.Filtration.Stabilize

/-! Evaluating the bidegree filtration on one stabilized subsequence. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter MvPolynomial

variable {K M Y Z : Type} [Field K] [Field M] [Algebra K M]
variable [Fintype Y] [Fintype Z] {D U : ℕ}

theorem aeval_mem_biSpan (y : Y → M) (z : Z → M) {p : MvPolynomial (Y ⊕ Z) K}
    (h : weightedTotalDegree (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) p ≤ D ∧
      weightedTotalDegree (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) p ≤ U) :
    aeval (Sum.elim y z) p ∈ biSpan K y z D U := by
  rw [p.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have h₁ := (le_weightedTotalDegree _ hd).trans h.1
  have h₂ := (le_weightedTotalDegree _ hd).trans h.2
  simp only [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h₁ h₂
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (biMon_mem K y z
    (a := (fun i ↦ d (.inl i), fun j ↦ d (.inr j))) h₁ h₂)

variable (τ : M →ₐ[K] SeqGerm K)
  {y : Y → M} {z : Z → M} {y' : ℕ → Y → K} {z' : ℕ → Z → K}

theorem germ_biMon
    (hy : ∀ i, τ (y i) = germMap K (fun n ↦ y' n i))
    (hz : ∀ j, τ (z j) = germMap K (fun n ↦ z' n j))
    (a : (Y → ℕ) × (Z → ℕ)) :
    τ (biMon y z a) = germMap K (fun n ↦ biMon (y' n) (z' n) a) := by
  have he : (fun n ↦ biMon (y' n) (z' n) a) =
      (∏ i, (fun n ↦ y' n i) ^ a.1 i) * (∏ j, (fun n ↦ z' n j) ^ a.2 j) := by
    ext n
    simp [biMon, Finset.prod_apply]
  rw [he]
  simp only [biMon, map_mul, map_prod, map_pow, hy, hz]

theorem germ_aeval {I : Type} {x : I → M} {x' : ℕ → I → K}
    (hx : ∀ i, τ (x i) = germMap K (fun n ↦ x' n i)) (p : MvPolynomial I K) :
    τ (aeval x p) = germMap K (fun n ↦ eval (x' n) p) := by
  have h : τ.comp (aeval x) = germEval x' := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, hx, germEval_apply]
    simp
  rw [← germEval_apply, ← h]
  rfl

omit [Fintype Y] [Fintype Z] in
theorem germ_aeval_sum
    (hy : ∀ i, τ (y i) = germMap K (fun n ↦ y' n i))
    (hz : ∀ j, τ (z j) = germMap K (fun n ↦ z' n j))
    (p : MvPolynomial (Y ⊕ Z) K) :
    τ (aeval (Sum.elim y z) p) =
      germMap K (fun n ↦ eval (Sum.elim (y' n) (z' n)) p) := by
  exact germ_aeval τ (x' := fun n ↦ Sum.elim (y' n) (z' n))
    (fun i ↦ by cases i with
      | inl i => exact hy i
      | inr j => exact hz j) p

end OrbitProof
