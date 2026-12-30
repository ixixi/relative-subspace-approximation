module

public import OrbitProof.Estimates.WeightSpec

/-! # Uniform choices preceding the plane and both bases -/

@[expose] public noncomputable section
namespace OrbitProof

open Filter Finset
open scoped Classical Topology

theorem smallestPositive {I : Type} [Finite I] (u : I → ℝ) :
    ∃ x : ℝ, 0 < x ∧ ∀ i, 0 < u i → x ≤ u i := by
  let s := ((Set.finite_range u).toFinset.filter (0 < ·))
  by_cases hs : s.Nonempty
  · have hm := min'_mem s hs
    exact ⟨s.min' hs, (mem_filter.mp hm).2,
      fun i hi => min'_le _ _ (mem_filter.mpr ⟨by simp, hi⟩)⟩
  · exact ⟨1, one_pos, fun i hi => False.elim (hs ⟨u i, mem_filter.mpr ⟨by simp, hi⟩⟩)⟩

def UniformGap {I D : Type} (u : I → ℝ) (v : D → ℝ) (ξ : ℝ) : Prop :=
  ∀ {R : Type} [Fintype R] (f : R ↪ I) (B : R ↪ D),
    (Fintype.card R : ℝ) < (∑ i, u (f i)) + ∑ j, v (B j) →
    ξ ≤ (∑ i, u (f i)) + (∑ j, v (B j)) - Fintype.card R

/-- R may be chosen after the plane. Images of embeddings avoid any
choice of dimensions in advance. -/
theorem uniformGap {I D : Type} [Finite I] [Finite D] (u : I → ℝ) (v : D → ℝ) :
    ∃ ξ, 0 < ξ ∧ UniformGap u v ξ := by
  obtain ⟨ξ, hx, he⟩ := smallestPositive (fun p : Finset I × Finset D =>
    (∑ i ∈ p.1, u i) + (∑ j ∈ p.2, v j) - p.1.card)
  refine ⟨ξ, hx, ?_⟩
  intro R _ f B h
  have hh := he (univ.map f, univ.map B)
  simpa only [sum_map, card_map, card_univ] using hh (by
    simp only [sum_map, card_map, card_univ, sub_pos]; exact h)

theorem maxPrecision {I : Type} [Finite I] (w : I → ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ i, w i + 2 ≤ T := by
  obtain ⟨b, hb⟩ := (Set.finite_range w).bddAbove
  exact ⟨max 1 (b+2), le_max_left _ _,
    fun i => (add_le_add_left (hb (Set.mem_range_self i)) 2).trans (le_max_right _ _)⟩

theorem chooseRatio (d : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ d * δ < ξ / 4 := by
  let δ := ξ / (4 * ((d : ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (4 * ((d : ℝ)+1)) = ξ := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ, hd, by linarith⟩

theorem choosePrecision {ξ δ η₀ C : ℝ} {d : ℕ} (hξ : 0 < ξ) (hδ : d * δ < ξ / 4)
    (hη : 0 < η₀) (hC : 0 < C) (B : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ C*σ ≤ η₀ ∧
      d * ((1+δ) * (1+B*(C*σ))-1) < ξ / 2 := by
  let f := fun σ : ℝ => d * ((1+δ) * (1+B*(C*σ))-1)
  have hf : Continuous f := by unfold f; fun_prop
  have ha : f 0 < ξ / 2 := by simp [f]; linarith
  have hb : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hu : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hv : ∀ᶠ x : ℝ in 𝓝[>] 0, x < η₀/C := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hη hC))
  obtain ⟨σ,hσ,h₁,h₂,h₃⟩ := (hp.and (hu.and (hv.and (hb.eventually (gt_mem_nhds ha))))).exists
  exact ⟨σ, hσ, h₁.le, by rw [mul_comm]; exact (le_div_iff₀ hC).mp h₂.le, h₃⟩

theorem weightedComparison {ξ δ B b r d u h ℓ s t : ℝ}
    (_hξ : 0 < ξ) (hδ : 0 < δ) (hb : 0 ≤ b) (hb' : b ≤ B) (hr : 0 ≤ r) (hrd : r ≤ d)
    (hu : 0 < u) (hh : u ≤ h) (ht : 0 ≤ t)
    (hsmall : d * ((1+δ)*(1+B)-1) < ξ/2)
    (hdim : ℓ ≤ (1+δ)*r*u) (hsave : 0 ≤ ℓ - u*s + -h*t + ℓ*b)
    (hgap : r < s + t → ξ ≤ s + t - r) : s + t ≤ r := by
  by_contra! hn
  have h₁ : u * (s+t) ≤ ℓ * (1+b) := by
    linarith [mul_le_mul_of_nonneg_right hh ht]
  have h₂ : u * (s+t) ≤ (1+δ)*r*u*(1+B) :=
    h₁.trans (mul_le_mul hdim (by linarith) (by positivity) (by positivity))
  have h₃ : 0 ≤ (1+δ)*(1+B)-1 := by nlinarith [mul_nonneg hδ.le (hb.trans hb')]
  have h₄ := (mul_le_mul_of_nonneg_right hrd h₃).trans_lt hsmall
  have h₅ : (1+δ)*r*(1+B) < s + t := by linarith [hgap hn]
  linarith [mul_lt_mul_of_pos_left h₅ hu]

end OrbitProof
