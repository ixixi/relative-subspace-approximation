module

public import OrbitProof.Pivot.Limit

/-!
# The finite coordinate criterion for formal convergence

Every basis of the left field gives the same convergence test. The finite
support bound is uniform on a tail of the sequence.
-/

@[expose] public noncomputable section

open TensorProduct Filter Topology Module

namespace OrbitProof.TensorTendsto

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]
  (b : Basis ι k Ω) {f : ℕ → Ω ⊗[k] ℂ} {x : Ω ⊗[k] ℂ}

def coefficient (z : Ω ⊗[k] ℂ) (i : ι) : ℂ :=
  ((Basis.singleton Unit ℂ).tensorProduct b).repr ((TensorProduct.comm k Ω ℂ) z) ((), i)

@[simp] theorem coefficient_tmul (a : Ω) (u : ℂ) (i : ι) :
    coefficient b (a ⊗ₜ[k] u) i = algebraMap k ℂ (b.repr a i) * u := by
  simp [coefficient, Basis.tensorProduct_repr_tmul_apply, Algebra.smul_def]

theorem finite_support (h : TensorTendsto f x) :
    ∃ s : Finset ι, ∀ᶠ n in atTop, ∀ i ∉ s, coefficient b (f n) i = 0 := by
  classical
  induction h with
  | tmul a h =>
    refine ⟨(b.repr a).support, Eventually.of_forall fun n i hi => ?_⟩
    simp only [Finsupp.mem_support_iff, not_not] at hi
    simp [hi]
  | add _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, ?_⟩
    filter_upwards [hs, ht] with n hn hm
    intro i hi
    rw [Finset.mem_union, not_or] at hi
    simp only [coefficient, map_add, Finsupp.add_apply]
    exact (congrArg₂ (· + ·) (hn _ hi.1) (hm _ hi.2)).trans (add_zero _)
  | congr _ he ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, ?_⟩
    filter_upwards [hs, he] with n hn he'
    rwa [← he']

theorem reconstruct (s : Finset ι) (h : ∀ i ∉ s, coefficient b x i = 0) :
    ∑ i ∈ s, b i ⊗ₜ[k] coefficient b x i = x := by
  classical
  apply (TensorProduct.comm k Ω ℂ).injective
  apply ((Basis.singleton Unit ℂ).tensorProduct b).ext_elem
  rintro ⟨_, j⟩
  change coefficient b _ j = coefficient b _ j
  have hs (u : ι → Ω ⊗[k] ℂ) :
      coefficient b (∑ i ∈ s, u i) j = ∑ i ∈ s, coefficient b (u i) j := by
    simp [coefficient, map_sum, Finsupp.finsetSum_apply]
  rw [hs]
  by_cases hj : j ∈ s
  · simp [Finsupp.single_apply, hj]
  · simp [Finsupp.single_apply, hj, h j hj]

/-- The fixed finite left space may be chosen as the span of finitely many
vectors in any prescribed ground-field basis. -/
theorem iff_coordinates :
    TensorTendsto f x ↔
      (∃ s : Finset ι, ∀ᶠ n in atTop, ∀ i ∉ s, coefficient b (f n) i = 0) ∧
      ∀ i, Tendsto (fun n => coefficient b (f n) i) atTop (𝓝 (coefficient b x i)) := by
  constructor
  · exact fun h => ⟨h.finite_support b, fun i => h.coord b ((), i)⟩
  rintro ⟨⟨s, hs⟩, h⟩
  have hx : ∀ i ∉ s, coefficient b x i = 0 := by
    intro i hi
    exact tendsto_nhds_unique (h i)
      (tendsto_const_nhds.congr' (hs.mono fun _ hn => (hn i hi).symm))
  have ht := TensorTendsto.sum (u := fun n i => b i ⊗ₜ[k] coefficient b (f n) i)
    s (fun i _ => TensorTendsto.tmul (b i) (h i))
  rw [reconstruct b s hx] at ht
  exact ht.congr (hs.mono fun _ hn => reconstruct b s hn)

end OrbitProof.TensorTendsto
