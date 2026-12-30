module

public import OrbitProof.Filtration.Plateau

/-! Descent of all block presentations and independence on arbitrary coordinate bases. -/

@[expose] public noncomputable section

namespace OrbitProof

open Module Submodule Matrix

variable {D R K M : Type} [Fintype D] [Fintype R] [Field K] [Field M] [Algebra K M]

/-- The value map on the direct sum of blocks. -/
def blockSum (a : D → M) (A : Submodule K M) : (D → A) →ₗ[K] M where
  toFun w := (fun j ↦ (w j : M)) ⬝ᵥ a
  map_add' u v := add_dotProduct (fun j ↦ (u j : M)) (fun j ↦ (v j : M)) a
  map_smul' c u := smul_dotProduct c (fun j ↦ (u j : M)) a

abbrev blockSpace (a : D → M) (A : Submodule K M) := LinearMap.range (blockSum a A)

def rowSum (C : Matrix D R M) (A : Submodule K M) : (D → A) →ₗ[K] (R → M) where
  toFun w := (fun j ↦ (w j : M)) ᵥ* C
  map_add' u v := add_vecMul C (fun j ↦ (u j : M)) (fun j ↦ (v j : M))
  map_smul' c u := smul_vecMul c (fun j ↦ (u j : M)) C

theorem lift {a : D → M} {A : Submodule K M} {C : Matrix D R M} {v : R → M}
    (hC : ∀ i, C.col i ∈ commonKernel (relationSpan a A)) (ha : C *ᵥ v = a) :
    ∃ ψ : blockSpace a A →ₗ[K] (R → M), Function.Injective ψ ∧
      ∀ w : D → A, ψ ((blockSum a A).rangeRestrict w) = (fun j ↦ (w j : M)) ᵥ* C := by
  let f := blockSum a A
  let g := rowSum C A
  have he : LinearMap.ker f = LinearMap.ker g := by
    ext w
    simp only [LinearMap.mem_ker]
    constructor
    · intro hw
      have hm : (fun j ↦ (w j : M)) ∈ relationSpan a A :=
        subset_span ⟨fun j ↦ (w j).property, hw⟩
      exact funext fun i ↦ hC i _ hm
    · intro hw
      change (fun j ↦ (w j : M)) ⬝ᵥ a = 0
      change (fun j ↦ (w j : M)) ᵥ* C = 0 at hw
      rw [← ha, dotProduct_mulVec, hw, zero_dotProduct]
  let l := (LinearMap.ker f).liftQ g he.le
  have hi : Function.Injective l := LinearMap.ker_eq_bot.mp (ker_liftQ_eq_bot _ g he.le he.ge)
  refine ⟨l.comp f.quotKerEquivRange.symm.toLinearMap, hi.comp f.quotKerEquivRange.symm.injective,
    fun w ↦ ?_⟩
  change l (f.quotKerEquivRange.symm (f.quotKerEquivRange (Submodule.Quotient.mk w))) = g w
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem block_single [DecidableEq D] (a : D → M) (A : Submodule K M) (j : D) (x : A) :
    blockSum a A (Pi.single j x) = (x : M) * a j := by
  change (fun i ↦ (((Pi.single j x : D → A) i) : M)) ⬝ᵥ a = _
  have he : (fun i ↦ (((Pi.single j x : D → A) i) : M)) = Pi.single j (x : M) := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  rw [he, single_dotProduct]

theorem block_mem (a : D → M) {A : Submodule K M} (j : D) {x : M} (hx : x ∈ A) :
    x * a j ∈ blockSpace a A := by
  classical
  exact ⟨Pi.single j ⟨x, hx⟩, block_single a A j _⟩

/-- Block lower bound, stated also for bases chosen only in the moving field. -/
theorem block_injective [DecidableEq R] {a : D → M} {A : Submodule K M}
    {C : Matrix D R M} (hC : ∀ i, C.col i ∈ commonKernel (relationSpan a A))
    {v : R → M} (ha : C *ᵥ v = a) (B : R → D) (hB : IsUnit (C.submatrix B id)) :
    Function.Injective (blockSum (a ∘ B) A) := by
  classical
  obtain ⟨ψ,-,hψ⟩ := lift hC ha
  have hsingle (j : D) (x : A) :
      ψ ⟨(x : M) * a j, block_mem a j x.property⟩ = (x : M) • C.row j := by
    have he : (blockSum a A).rangeRestrict (Pi.single j x) =
        ⟨(x : M) * a j, block_mem a j x.property⟩ := Subtype.ext (block_single ..)
    rw [← he, hψ]
    have h : (fun i ↦ (((Pi.single j x : D → A) i) : M)) = Pi.single j (x : M) := by
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [h, single_vecMul]
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun w hw ↦ ?_)
  have he : ∑ i, (⟨(w i : M) * a (B i), block_mem a (B i) (w i).property⟩ :
      blockSpace a A) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hw
  have hf := congrArg ψ he
  rw [map_sum, map_zero] at hf
  simp_rw [hsingle] at hf
  have hz : (fun i ↦ (w i : M)) ᵥ* (C.submatrix B id) = 0 := by
    ext i
    simpa [Finset.sum_apply, vecMul, dotProduct, row] using congrFun hf i
  have hg := vecMul_injective_of_isUnit hB (hz.trans (zero_vecMul _).symm)
  exact funext fun i ↦ Subtype.ext (congrFun hg i)

theorem block_range_le (a : D → M) (A : Submodule K M) (B : R → D) :
    blockSpace (a ∘ B) A ≤ blockSpace a A := by
  rintro _ ⟨w,rfl⟩
  exact Submodule.sum_mem _ fun i _ ↦ block_mem a (B i) (w i).property

theorem block_lower [DecidableEq R] {a : D → M} {A : Submodule K M} [Module.Finite K A]
    {C : Matrix D R M} (hC : ∀ i, C.col i ∈ commonKernel (relationSpan a A))
    {v : R → M} (ha : C *ᵥ v = a) (B : R → D) (hB : IsUnit (C.submatrix B id)) :
    Fintype.card R * finrank K A ≤ finrank K (blockSpace a A) := by
  have h := Submodule.finrank_mono (block_range_le a A B)
  rw [blockSpace, LinearMap.finrank_range_of_inj (block_injective hC ha B hB),
    Module.finrank_pi_fintype] at h
  simpa using h

end OrbitProof
