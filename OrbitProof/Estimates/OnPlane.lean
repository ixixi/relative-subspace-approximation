module

public import OrbitProof.Estimates.RankTest
public import OrbitProof.Estimates.Threshold
public import OrbitProof.Estimates.WeightStage
public import OrbitProof.Orbit.Subsequence

/-! # Both row tests on one fixed chart -/

public section
namespace OrbitProof

open NumberField Filter Matrix Module Submodule
open scoped TensorProduct Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {Ω : IntermediateField k ℂ}
    {M : Type} [Field M] [Algebra K M]
    {Y Z R J D I A : Type} [Fintype Y] [Fintype Z] [Fintype R] [Fintype J] [Fintype D]
    [DecidableEq R] [DecidableEq J] [DecidableEq D] [Fintype A] [Nonempty R]
    {τ : M →ₐ[K] SeqGerm K} {W : Matrix J D M} {w : ℕ → Matrix J D K}
    {a : D → M} {x : ℕ → D → ℤ} {y : Y → M} {z : Z → M}
    {y' : ℕ → Y → K} {z' : ℕ → Z → K}
    {m d t l p l₀ p₀ lmax : ℕ} {η η₀ δ ξ μ : ℝ} {rank : Prop}
    {S : Finset ℕ} {x₀ : D → ℝ} {L : Matrix I D (composite Ω)} {v : I → ℝ} {s β : D → ℝ}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 900000 in
theorem onPlane (hΩ : ST Ω) (hs : Ω.LinearDisjoint orbitField)
    (g : MovingChart τ W w a (fun n j => (x n j : K)) R)
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ j, τ (a j) = germMap K (fun n => (x n j : K)))
    (hrep : Represents τ W w) (hrel : ∀ j, W.row j ∈ relations a (biSpan K y z l₀ p₀))
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z (l+d) (p+t)))
    (hblocks : ∀ B : R → D, (g.L.submatrix B id).det ≠ 0 →
      Function.Injective (blockSum (a ∘ B) (biSpan K y z (l+d) (p+t))))
    (hdim : (finrank K (blockSpace a (biSpan K y z (l+d) (p+t))) : ℝ) ≤
      (1+δ)*Fintype.card R*finrank K (biSpan K y z l p))
    (hm : 0 < m) (hη : 0 ≤ η) (hle : η ≤ η₀)
    (hh : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y' n i : ℂ) ≤ η * scaleNat (x n))
    (ha : ∀ j, IsAux m (fun n => scaleNat (x n)) (fun n => (z' n j : ℂ)))
    (hx : WeightData (composite Ω).val.toRingHom S x x₀ L v s β)
    (hξ : 0 < ξ) (hδ : 0 < δ) (hl : l+d ≤ lmax) (hl₀ : l₀ ≤ lmax)
    (hgap : UniformGap (rowWeight v s) (fun j => s j - β j) ξ)
    (hμ : ∀ i, 0 < rowWeight v s i → μ ≤ rowWeight v s i)
    (hsmall : Fintype.card D * ((1+δ)*(1+blockFactor K Y * lmax * η)-1) < ξ/2)
    (hex : rank → RankTest Ω K Y (Fintype.card D * (d + lmax)) m μ η₀)
    (hr : ∀ f : R ↪ I ⊕ D, (restrictedRows (sharp hs) (rightScalar Ω) L g.L f).det ≠ 0 →
      ∃ c : R → D → A → Ω, ∃ F b P₀, TestRows d t (y' ∘ g.φ) (z' ∘ g.φ) (x ∘ g.φ)
        (rowWeight v s ∘ f) g.L c F b P₀) :
    WeightInequality (sharp hs) (rightScalar Ω) L v s β g.L ∧
      (rank → PositiveRankLoss (sharp hs) (rightScalar Ω) L v s g.L) := by
  have ht := g.mono.tendsto_atTop
  have hx' := hx.subseq ht
  have hcard : Fintype.card R + Fintype.card J = Fintype.card D := by
    rw [← Fintype.card_sum, Fintype.card_congr g.e]
  have hrD : Fintype.card R ≤ Fintype.card D := by omega
  have hjD : Fintype.card J ≤ Fintype.card D := by omega
  have hh' := ht.eventually hh
  have ha' := fun j => (ha j).subseq ht
  constructor
  · intro f hf B hB
    obtain ⟨c,F,b,P₀,hrow⟩ := hr f hf
    have hW : W *ᵥ a = 0 := funext fun j => (hrel j).2
    have hg := weightStage hΩ (y' := y') (z' := z') g hy hz hu hW hspan hm hη hh' ha'
      hx' hrow B (hblocks B hB)
    have hu := biSpan_pos K y z l p
    have hhi := Submodule.finrank_mono (biSpan_mono K y z
      (Nat.le_add_right l d) (Nat.le_add_right p t))
    have hb := (blockFactor_pos K Y).le
    exact weightedComparison hξ hδ (mul_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hη)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hb) hη)
      (Nat.cast_nonneg _) (Nat.cast_le.mpr hrD) (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr hhi)
      (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hx.bounds (B j)).2.1)
      hsmall hdim hg (hgap f B)
  · intro htest f hf
    by_contra! hw
    obtain ⟨c,F,b,P₀,hrow⟩ := hr f hf
    have hdeg : Fintype.card R * d + Fintype.card J * l₀ ≤ Fintype.card D * (d + lmax) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hrD) (Nat.mul_le_mul hjD hl₀)
    refine hex htest (y := y') (z := z') (l := l₀) (p := p₀) g hdeg hy hz hrep
      (fun j i => (hrel j).1 i) hx'.large hx'.scale ?_ ha' hrow (fun i => hμ _ (hw i))
    filter_upwards [hh'] with n hn
    exact fun i => (hn i).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

end OrbitProof
