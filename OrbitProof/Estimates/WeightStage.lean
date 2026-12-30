module

public import OrbitProof.Estimates.Block
public import OrbitProof.Estimates.TestRows
public import OrbitProof.Pivot.ArchAt

/-! # Joint archimedean and finite savings on a stabilized plane -/

public section
namespace OrbitProof

open NumberField Filter Module Submodule Matrix MvPolynomial
open scoped TensorProduct Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {Ω : IntermediateField k ℂ}
    {M : Type} [Field M] [Algebra K M]
    {Y Z R J D I A : Type} [Fintype Y] [Fintype Z] [Fintype R] [Fintype J] [Fintype D]
    [DecidableEq R] [DecidableEq J] [Fintype A] [Nonempty R]
    {τ : M →ₐ[K] SeqGerm K} {W : Matrix J D M} {w : ℕ → Matrix J D K}
    {a : D → M} {x : ℕ → D → ℤ} {y : Y → M} {z : Z → M}
    {y' : ℕ → Y → K} {z' : ℕ → Z → K}
    {m d t l p : ℕ} {η : ℝ} {weight : R → ℝ}
    {c : R → D → A → Ω} {f : R → D → A → ℕ → ℂ} {b : ℕ → ℂ}
    {P₀ : Matrix R D (Ω ⊗[k] ℂ)}

set_option maxHeartbeats 900000 in
/-- The complete estimate, before using the plateau to remove all dimensions. -/
theorem weightStage (hΩ : ST Ω)
    (g : MovingChart τ W w a (fun n j => (x n j : K)) R)
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ j, τ (a j) = germMap K (fun n => (x n j : K)))
    (hW : W *ᵥ a = 0)
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z (l+d) (p+t)))
    (hm : 0 < m) (hη : 0 ≤ η)
    (hh : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y' (g.φ n) i : ℂ) ≤ η * scaleNat (x (g.φ n)))
    (ha : ∀ j, IsAux m (fun n => scaleNat (x (g.φ n))) (fun n => (z' (g.φ n) j : ℂ)))
    {S : Finset ℕ} {x₀ : D → ℝ} {L : Matrix I D (composite Ω)} {v : I → ℝ} {s β : D → ℝ}
    (hx : WeightData (composite Ω).val.toRingHom S (x ∘ g.φ) x₀ L v s β)
    (hr : TestRows d t (y' ∘ g.φ) (z' ∘ g.φ) (x ∘ g.φ) weight g.L c f b P₀)
    (B : R ↪ D) (hinj : Function.Injective (blockSum (a ∘ B) (biSpan K y z (l+d) (p+t)))) :
    let h := finrank K (biSpan K y z (l+d) (p+t))
    let u := finrank K (biSpan K y z l p)
    let ℓ := finrank K (blockSpace a (biSpan K y z (l+d) (p+t)))
    0 ≤ (ℓ : ℝ) - u * (∑ i, weight i) + -(h : ℝ) * (∑ r, (s (B r) - β (B r))) +
      ℓ * (blockFactor K Y * ((l+d : ℕ) : ℝ) * η) := by
  obtain ⟨S', hsub, hs⟩ := marksFor K hm (abovePrimes K S).finite
  obtain ⟨T, _, ⟨lo⟩⟩ := monomialBasis K y z l p
  obtain ⟨H, _, ⟨hi⟩⟩ := monomialBasis K y z (l+d) (p+t)
  obtain ⟨U, _, r, j, ι, he, hind, hgen, hcard⟩ := hi.block B hinj
  have : Nonempty H := Fintype.card_pos_iff.mp (hi.card.symm ▸ biSpan_pos K y z _ _)
  have : Nonempty U := Nonempty.map ι inferInstance
  let V (n : ℕ) (u : U) := biMon (y' (g.φ n)) (z' (g.φ n)) (hi.index (j u))
  let X (n : ℕ) (u : U) := (x (g.φ n) (r u) : K)
  have hv := (hi.independentTail τ hy hz hu r j hind).comp g.mono.tendsto_atTop
  have hg := stageGain hΩ hs hx.scale hη (y := y' ∘ g.φ) (z := z' ∘ g.φ) hh ha
    (fun u => hi.index (j u)) (fun u => hi.mem (j u)) X V (fun _ _ => rfl) hv
    (B := 1) zero_le_one (by
      refine .of_forall fun n u => ?_
      rw [one_mul]; exact int_height_scale K _ _)
    (.of_forall fun _ _ => Away.int _ _)
    (b := (Fintype.card U : ℝ) - Fintype.card T * ∑ i, weight i)
    (e := -(Fintype.card H : ℝ) * ∑ i, (s (B i) - β (B i)))
    (by
      intro v φ hφ
      obtain ⟨q, hq, heq⟩ := hr.poly v.embedding
      exact g.monomialArch hy hz hu lo hi hW hspan r j hind hgen v c f (fun _ _ => q)
        (fun _ _ => hq) (.of_forall fun n i j α => heq i j α n)
        hr.nonzero hr.limit hr.det weight hx.scale hr.residual hφ)
    (hx.finiteRate hsub r B ι he)
  rw [lo.card, hi.card, hcard] at hg
  exact hg

end OrbitProof
