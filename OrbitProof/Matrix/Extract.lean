module

public import OrbitProof.Matrix.Exponents

/-! Compactness of normalized vectors, coordinate rates and capped weights. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Filter Finset Real
open scoped Topology

variable {D I F : Type} [Fintype D] [Fintype I] [Field F]

def err (e : F →+* ℂ) (L : Matrix I D F) (a : D → ℤ) (i : I) : ℝ :=
  ‖∑ j, e (L i j) * (a j : ℂ)‖

theorem extract {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {a : ℕ → D → ℤ} {e : F →+* ℂ} {L : Matrix I D F} (P : Finset D)
    {δ ρ k c : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ ρ) (hρ : ρ ≤ 1) (hc : 0 < c)
    (hA : Tendsto (fun n ↦ vecHeight (a n)) atTop atTop)
    (hm : ∀ᶠ n in atTop, ∃ j ∈ P, c ≤ |(a n j : ℝ) / vecHeight (a n)|)
    (hE : ∀ᶠ n in atTop, ∀ i, err e L (a n) i ≤ vecHeight (a n) ^ (1-ρ))
    (hv : ∀ᶠ n in atTop, (∏ j ∈ P, out S (a n j)) * (∏ i, err e L (a n) i) <
      vecHeight (a n) ^ ((Fintype.card I : ℝ) * (1-k) - δ)) :
    ∃ (φ : ℕ → ℕ) (a₀ : D → ℝ) (w : I → ℝ) (t β : D → ℝ),
      StrictMono φ ∧ WeightData e S (a ∘ φ) a₀ L w t β ∧ (∃ j ∈ P, a₀ j ≠ 0) ∧
      (∀ i, ρ ≤ w i) ∧ ∑ j ∈ P, β j < ∑ i, (w i - k) := by
  classical
  let A n := vecHeight (a n)
  let cap := (Fintype.card D : ℝ) + 2
  have hcap : ρ ≤ cap := hρ.trans (by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card D)])
  let tests n j := decide (a n j = 0)
  have hf : ∃ᶠ n in atTop, ∃ s : D → Bool, tests n = s :=
    Frequently.of_forall fun n ↦ ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := frequently_exists.mp hf
  have hf' : ∃ᶠ n in atTop, ∃ j ∈ P, tests n = s ∧ c ≤ |(a n j : ℝ) / A n| := by
    apply (hs.and_eventually hm).mono
    rintro n ⟨hs',j,hj,hm'⟩
    exact ⟨j,hj,hs',hm'⟩
  obtain ⟨j,hj⟩ := frequently_exists.mp hf'
  obtain ⟨ψ,hψ,h⟩ := extraction_of_frequently_atTop
    (hj.and_eventually ((hA.eventually (eventually_gt_atTop 1)).and (hE.and hv)))
  let V (n : ℕ) : (D → ℝ) × (D → ℝ) × (D → ℝ) × (I → ℝ) :=
    (fun d ↦ (a n d : ℝ) / A n, fun d ↦ log ‖a n d‖ / log (A n),
     fun d ↦ log (out S (a n d)) / log (A n), fun i ↦ capped (A n) cap (err e L (a n) i))
  have hb n : V (ψ n) ∈ Set.Icc (fun _ ↦ (-1 : ℝ), 0, 0, fun _ ↦ ρ)
      (fun _ ↦ (1 : ℝ), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ cap) := by
    have b := vector_bounds S (h n).2.1
    have b' i := capped_bounds (h n).2.1 hcap (norm_nonneg _) ((h n).2.2.1 i)
    exact ⟨⟨fun d ↦ (abs_le.mp (b d).1).1, fun d ↦ (b d).2.1.1, fun d ↦ (b d).2.2.1,
      fun i ↦ (b' i).1⟩,fun d ↦ (abs_le.mp (b d).1).2, fun d ↦ (b d).2.1.2,
      fun d ↦ (b d).2.2.2, fun i ↦ (b' i).2.1⟩
  obtain ⟨⟨a₀,t,β,w⟩,hb',θ,hθ,hv'⟩ := isCompact_Icc.tendsto_subseq hb
  let φ := ψ ∘ θ
  have hφ : StrictMono φ := hψ.comp hθ
  have hl (j) : Tendsto (fun n ↦ (a (φ n) j : ℝ) / A (φ n)) atTop (𝓝 (a₀ j)) :=
    tendsto_pi_nhds.mp hv'.fst_nhds j
  have ht (j) : Tendsto (fun n ↦ log ‖a (φ n) j‖ / log (A (φ n))) atTop (𝓝 (t j)) :=
    tendsto_pi_nhds.mp hv'.snd_nhds.fst_nhds j
  have ho (j) : Tendsto (fun n ↦ log (out S (a (φ n) j)) / log (A (φ n))) atTop (𝓝 (β j)) :=
    tendsto_pi_nhds.mp hv'.snd_nhds.snd_nhds.fst_nhds j
  have hw (i) : Tendsto (fun n ↦ capped (A (φ n)) cap (err e L (a (φ n)) i)) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp hv'.snd_nhds.snd_nhds.snd_nhds i
  have hj₀ : c ≤ |a₀ j| :=
    ge_of_tendsto (hl j).abs (.of_forall fun n ↦ (h (θ n)).1.2.2)
  have hj' := abs_pos.mp (hc.trans_le hj₀)
  have hw' (i) : ρ ≤ w i := hb'.1.2.2.2 i
  refine ⟨φ,a₀,w,t,β,hφ,⟨hS,hA.comp hφ.tendsto_atTop,hl,?_,?_,ht,ho,
    fun i ↦ hk.trans (hk'.trans (hw' i)),?_⟩,⟨j,(h 0).1.1,hj'⟩,hw',?_⟩
  · exact fun hz ↦ hj' (congrFun hz j)
  · intro d
    have hh n : decide (a (φ n) d = 0) = s d := congrFun (h (θ n)).1.2.1 d
    by_cases hs' : s d = true
    · exact Or.inl fun n ↦ of_decide_eq_true ((hh n).trans hs')
    · exact Or.inr fun n hd ↦ hs' ((hh n).symm.trans (decide_eq_true hd))
  · intro i ε hε
    filter_upwards [(hw i).eventually (lt_mem_nhds (show w i - ε < w i by linarith))]
      with n hn
    have hh := (h (θ n)).2
    exact (capped_bounds hh.1 hcap (norm_nonneg _) (hh.2.1 i)).2.2.trans
      (rpow_le_rpow_of_exponent_le hh.1.le (by dsimp [A,φ,Function.comp,err] at hn ⊢; linarith))
  · apply lt_of_lt_of_le (lt_add_of_pos_right _ hδ)
    apply le_of_tendsto_of_tendsto ((tendsto_finsetSum P (fun j _ ↦ ho j)).add_const δ)
      (tendsto_finsetSum univ (fun i _ ↦ (hw i).sub_const k))
    exact .of_forall fun n ↦ excess S P rfl (h (θ n)).2.1 hk' hρ hδ' (fun i ↦ norm_nonneg _)
      (h (θ n)).2.2.1 (h (θ n)).2.2.2

omit [Fintype I] in
theorem small {S : Finset ℕ} {a : ℕ → D → ℤ} {e : F →+* ℂ} {L : Matrix I D F}
    {a₀ t β : D → ℝ} {w : I → ℝ} (h : WeightData e S a a₀ L w t β)
    (j : D) {τ : ℝ} (hτ : τ ≤ 1)
    (hc : ∀ᶠ n in atTop, ‖a n j‖ ≤ vecHeight (a n) ^ (1-τ)) : t j ≤ 1 - τ := by
  apply le_of_tendsto (h.size j)
  filter_upwards [h.large.eventually (eventually_gt_atTop 1), hc] with n hn hm
  by_cases hz : a n j = 0
  · simpa [hz] using sub_nonneg.mpr hτ
  have hlog := log_le_log (norm_pos_iff.mpr hz) hm
  rw [log_rpow (zero_lt_one.trans hn)] at hlog
  exact (div_le_iff₀ (log_pos hn)).mpr hlog

end OrbitProof.Products
