module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Selecting a nonsingular minor with constraints on the columns

The row levels may coincide. The induction adds a single row at a time, keeping
every earlier choice, including choices at the same level. All kernels are over
the original coefficient field.
-/

@[expose] public section

open Matrix

namespace OrbitProof

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- Full row rank on the permitted columns at every level. -/
def PrefixRank (Q : Matrix I J K) (level : I → ℕ) (D : ℕ → Set J) : Prop :=
  ∀ h (ρ : I → K), (∀ i, h < level i → ρ i = 0) →
    (∀ c ∈ D h, (ρ ᵥ* Q) c = 0) → ρ = 0

private theorem permitted (Q : Matrix I J K) (level : I → ℕ) (D : ℕ → Set J)
    (hq : PrefixRank Q level D) (i : I) : (D (level i)).Nonempty := by
  by_contra h
  have h0 := hq (level i) (Pi.single i 1) (by
    intro j hj
    exact Pi.single_eq_of_ne (by rintro rfl; exact lt_irrefl _ hj) _) (by
    intro c hc
    exact (h ⟨c, hc⟩).elim)
  simpa using congrFun h0 i

private theorem chooseColumns (Q : Matrix I J K) (level : I → ℕ) (D : ℕ → Set J)
    (hq : PrefixRank Q level D) (s : Finset I) :
    ∃ f : I → J, (∀ i ∈ s, f i ∈ D (level i)) ∧
      ∀ ρ : I → K, (∀ i ∉ s, ρ i = 0) → (∀ i ∈ s, (ρ ᵥ* Q) (f i) = 0) → ρ = 0 := by
  classical
  induction s using Finset.induction_on_max_value level with
  | empty =>
    refine ⟨fun i => (permitted Q level D hq i).choose, by simp, ?_⟩
    exact fun ρ h _ => funext fun i => h i (by simp)
  | insert a s ha hm ih =>
    obtain ⟨f, hf, hind⟩ := ih
    -- On the old columns, a relation involving the new row is unique once
    -- its coefficient at a has been fixed to one.
    let R (ρ : I → K) := (∀ i ∉ insert a s, ρ i = 0) ∧
      (∀ i ∈ s, (ρ ᵥ* Q) (f i) = 0)
    have cancel : ∀ ρ : I → K, R ρ → ρ a = 0 → ρ = 0 := by
      intro ρ hρ h
      refine hind ρ (fun i hi => ?_) hρ.2
      by_cases hia : i = a
      · exact hia.symm ▸ h
      · exact hρ.1 i (by simp [hia, hi])
    have step : ∃ c ∈ D (level a), ∀ ρ : I → K, R ρ → (ρ ᵥ* Q) c = 0 → ρ = 0 := by
      by_cases h : ∃ ρ : I → K, R ρ ∧ ρ a ≠ 0
      · obtain ⟨ρ, hρ, haρ⟩ := h
        obtain ⟨c, hc, hne⟩ : ∃ c ∈ D (level a), (ρ ᵥ* Q) c ≠ 0 := by
          by_contra! bad
          have hh := hq (level a) ρ (by
            intro i hi
            refine hρ.1 i fun hi' => ?_
            rcases Finset.mem_insert.mp hi' with rfl | his
            · exact lt_irrefl _ hi
            · exact hi.not_ge (hm i his)) bad
          exact haρ (congrFun hh a)
        refine ⟨c, hc, ?_⟩
        intro σ hσ hσc
        have rel : (σ a) • ρ - (ρ a) • σ = 0 := by
          apply cancel
          · constructor
            · intro i hi
              simp [hρ.1 i hi, hσ.1 i hi]
            · intro i hi
              rw [sub_vecMul, smul_vecMul, smul_vecMul]
              simp [hρ.2 i hi, hσ.2 i hi]
          · simp [mul_comm]
        have hz := congrArg (fun u => (u ᵥ* Q) c) rel
        simp only [sub_vecMul, smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          hσc, mul_zero, sub_zero, zero_vecMul, Pi.zero_apply] at hz
        exact cancel σ hσ ((mul_eq_zero.mp hz).resolve_right hne)
      · obtain ⟨c, hc⟩ := permitted Q level D hq a
        exact ⟨c, hc, fun ρ hρ _ => cancel ρ hρ (by_contra fun hn => h ⟨ρ, hρ, hn⟩)⟩
    obtain ⟨c, hc, hstep⟩ := step
    have ne : ∀ i ∈ s, i ≠ a := fun _ hi he => ha (he ▸ hi)
    refine ⟨Function.update f a c, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hc
      · simpa [ne i his] using hf i his
    · intro ρ hρ hzero
      refine hstep ρ ⟨hρ, fun i hi => ?_⟩ ?_
      · simpa [ne i hi] using hzero i (Finset.mem_insert_of_mem hi)
      · simpa using hzero a (Finset.mem_insert_self _ _)

variable [Fintype J] [DecidableEq J]

/-- Replace exactly the rows selected by the embedding; retain the other
coordinate forms unchanged. -/
noncomputable def replaceRows (Q : Matrix I J K) (f : I ↪ J) : Matrix J J K :=
  Matrix.of (Function.extend f Q (1 : Matrix J J K))

omit [Fintype I] [DecidableEq I] [Fintype J] in
@[simp] theorem replaceRows_apply (Q : Matrix I J K) (f : I ↪ J) (i : I) :
    replaceRows Q f (f i) = Q i :=
  f.injective.extend_apply Q (1 : Matrix J J K) i

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem replaceRows_other (Q : Matrix I J K) (f : I ↪ J) {j : J} (hj : j ∉ Set.range f) :
    replaceRows Q f j = (1 : Matrix J J K) j :=
  Function.extend_apply' Q (1 : Matrix J J K) j hj

theorem replaceRows_det (Q : Matrix I J K) (f : I ↪ J)
    (hm : (Q.submatrix id f).det ≠ 0) : (replaceRows Q f).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrest : ∀ j ∉ Set.range f, v j = 0 := by
    intro j hj
    have eq := congrFun hz j
    change (replaceRows Q f j) ⬝ᵥ v = 0 at eq
    rw [replaceRows_other Q f hj] at eq
    exact (congrFun (Matrix.one_mulVec v) j).symm.trans eq
  have hr : Q.submatrix id f *ᵥ (v ∘ f) = 0 := by
    funext i
    have eq := congrFun hz (f i)
    change (replaceRows Q f (f i)) ⬝ᵥ v = 0 at eq
    rw [replaceRows_apply] at eq
    refine Eq.trans ?_ eq
    exact Fintype.sum_of_injective f f.injective _ _
      (fun j hj => by simp [hrest j hj]) (fun _ => rfl)
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hm hr
  apply hv
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj
    exact congrFun h0 i
  · exact hrest j hj

/-- A constrained minor and the full square system used for the
subspace-theorem input. -/
theorem PrefixRank.select {Q : Matrix I J K} {level : I → ℕ} {D : ℕ → Set J}
    (hq : PrefixRank Q level D) :
    ∃ f : I ↪ J, (∀ i, f i ∈ D (level i)) ∧
      (Q.submatrix id f).det ≠ 0 ∧ (replaceRows Q f).det ≠ 0 := by
  obtain ⟨f, hf, hind⟩ := chooseColumns Q level D hq Finset.univ
  have hm : (Q.submatrix id f).det ≠ 0 := by
    intro hz
    obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
    exact hv (hind v (by simp) (fun i _ => congrFun h i))
  have hi : Function.Injective f := by
    intro i j hij
    by_contra h
    exact hm (det_zero_of_column_eq h (fun k => by simp [hij]))
  let e : I ↪ J := ⟨f, hi⟩
  exact ⟨e, fun i => hf i (Finset.mem_univ i), hm, replaceRows_det Q e hm⟩

end OrbitProof
