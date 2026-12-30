module

public import OrbitProof.Estimates.OnPlane
public import OrbitProof.Estimates.FixedFormula
public import OrbitProof.Filtration.Result

/-! # The single witness selected before either row or coordinate bases -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Matrix Module Submodule
open scoped TensorProduct Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsGalois ℚ K]
    {Ω : IntermediateField k ℂ} {Y Z D I A : Type}
    [Fintype Y] [Fintype Z] [Fintype D] [DecidableEq D] [Fintype A]
    {m d t : ℕ} {η η₀ δ ξ μ T : ℝ} {rank : Prop}
    {x : ℕ → D → ℤ} {x₀ : D → ℝ} {S : Finset ℕ}
    {L : Matrix I D (composite Ω)} {v : I → ℝ} {s β : D → ℝ}

def CommonWitness (rank : Prop) (hs : Ω.LinearDisjoint orbitField)
    (x : ℕ → D → ℤ) (x₀ : D → ℝ) (L : Matrix I D (composite Ω))
    (v : I → ℝ) (s β : D → ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R) (C : Matrix D R ℝ),
    LimitPlane x x₀ C ∧ WeightInequality (sharp hs) (rightScalar Ω) L v s β C ∧
    (rank → PositiveRankLoss (sharp hs) (rightScalar Ω) L v s C)

theorem CommonWitness.restore {hs : Ω.LinearDisjoint orbitField} {φ : ℕ → ℕ}
    (h : CommonWitness rank hs (x ∘ φ) x₀ L v s β) : CommonWitness rank hs x x₀ L v s β := by
  obtain ⟨R,_,_,_,C,hc,hW,hP⟩ := h
  exact ⟨R, inferInstance, inferInstance, inferInstance, C, hc.restore, hW, hP⟩

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem WeightData.witness [Fintype (K ≃ₐ[ℚ] K)]
    (hΩ : ST Ω) (hs : Ω.LinearDisjoint orbitField)
    (hx : WeightData (composite Ω).val.toRingHom S x x₀ L v s β)
    {a : composite Ω} {c : I ⊕ D → D → A → Ω} {u : A → orbitField}
    (hc : ClearedRows (mixedRows L) a c u)
    (hm : 0 < m) (hη : 0 ≤ η) (hle : η ≤ η₀)
    (hξ : 0 < ξ) (hδ : 0 < δ)
    (hgap : UniformGap (rowWeight v s) (fun j => s j - β j) ξ)
    (hμ : ∀ i, 0 < rowWeight v s i → μ ≤ rowWeight v s i)
    (hT : 1 ≤ T) (hmax : ∀ i, rowWeight v s i ≤ T)
    (p : DegreeStages (Fintype.card ((K ≃ₐ[ℚ] K) × Y)) d (Fintype.card D) δ)
    (hsmall : Fintype.card D * ((1+δ)*(1+blockFactor K ((K ≃ₐ[ℚ] K) × Y) *
      p.low (Fintype.card D) * η)-1) < ξ/2)
    (hex : rank → RankTest Ω K ((K ≃ₐ[ℚ] K) × Y) (Fintype.card D *
      (d + p.low (Fintype.card D))) m μ η₀)
    {y : ℕ → Y → K} {z : ℕ → Z → K}
    {P : Formula K Y Z A} (hp : P.Bounded d t)
    (hh : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * scaleNat (x n))
    (ha : ∀ j, IsAux m (fun n => scaleNat (x n)) (fun n => (z n j : ℂ)))
    (happ : ∀ᶠ n in atTop, P.Approx (y n) (z n) (fun α => (u α : ℂ))
      (Real.exp (-T * scaleNat (x n)))) : CommonWitness rank hs x x₀ L v s β := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  let G := K ≃ₐ[ℚ] K
  obtain ⟨q⟩ := degreeStages (Fintype.card (G × Z)) t (Fintype.card D) hδ
  obtain ⟨φ,hφ,M,_,_,τ,X,U,V,hne,hinv,hX,hU,hV,hy,hz⟩ :=
    stabilize_inputs x hx.nonzero_all y z
  have ht := hφ.tendsto_atTop
  let y' (n : ℕ) := allConjugates (y (φ n))
  let z' (n : ℕ) := allConjugates (z (φ n))
  have hh' : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y' n i : ℂ) ≤ η * scaleNat (x (φ n)) :=
    (ht.eventually hh).mono fun n hn => allConjugates_height _ _ hn
  have ha' (j : G × Z) : IsAux m (fun n => scaleNat (x (φ n))) (fun n => (z' n j : ℂ)) :=
    (allConjugates_aux z ha j).subseq ht
  obtain ⟨i,hi,r,j,hr,_,W,w,g,hrep,hrel,_,hsp,hpl,hind,hpoint,_,_,_,hℓ,hblocks⟩ :=
    filtered_plane K.val.toRingHom (u := fun n d => (x (φ n) d : K))
      (H := fun n => vecHeight (x (φ n))) (b := x₀) hδ hU hV hne hinv hX
      (fun i => (hx.limit_complex K i).comp ht) p q
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  apply CommonWitness.restore (φ := φ)
  refine ⟨Fin r, inferInstance, inferInstance, inferInstance, g.L,
    ⟨hind, ⟨_, hpoint⟩, ?_⟩, ?_⟩
  · intro i hi
    apply g.vanish
    apply τ.injective
    change τ (X i) = τ 0
    rw [hX, map_zero]
    have hz : (fun n => (x (φ n) i : K)) = 0 := funext fun n => by
      simpa [Function.comp_apply] using congrArg (Int.cast (R := K)) (hi n)
    rw [hz, map_zero]
  · rw [p.next, q.next] at hpl hℓ hblocks
    have hl := p.monotone (show i+1 ≤ Fintype.card D from hi)
    rw [p.next] at hl
    refine onPlane (y' := y') (z' := z') (x := x ∘ φ) (A := A)
      hΩ hs g hy hz hX hrep hrel (hsp.trans hpl) hblocks
      (by simpa only [Fintype.card_fin] using hℓ)
      hm hη hle hh' ha' (hx.subseq ht) hξ hδ hl (p.monotone hi.le)
      hgap hμ hsmall hex ?_
    intro f hf
    have hψ := ht.comp g.mono.tendsto_atTop
    exact ⟨c ∘ f, (hx.subseq hψ).testRows (y := y ∘ φ ∘ g.φ) (z := z ∘ φ ∘ g.φ)
      hs hc hT hmax hp (hψ.eventually happ) f hf⟩

end OrbitProof
