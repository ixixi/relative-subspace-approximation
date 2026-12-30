module

public import OrbitProof.Filtration.Plane

/-! Applying both stages to a single stabilized sequence. -/

@[expose] public noncomputable section
namespace OrbitProof

open Filter Matrix Module Submodule
open scoped Topology

variable {Y Z D K M : Type} [Fintype Y] [Fintype Z] [Fintype D] [Field K]
  [Field M] [Algebra K M] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
/-- A single diagonal selection stabilizes the point coordinates and all
conjugates of the auxiliary variables. -/
theorem stabilize_inputs [Countable K] (a : ℕ → D → ℤ) (ha : ∀ n, a n ≠ 0)
    (y : ℕ → Y → K) (z : ℕ → Z → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (τ : M →ₐ[K] SeqGerm K)
      (u : D → M) (v : (K ≃ₐ[ℚ] K) × Y → M) (w : (K ≃ₐ[ℚ] K) × Z → M),
      u ≠ 0 ∧ (∀ (σ : K ≃ₐ[ℚ] K) j, conjugateGerm σ (τ (u j)) = τ (u j)) ∧
      (∀ j, τ (u j) = germMap K (fun n ↦ (a (φ n) j : K))) ∧
      HasConjugates τ v ∧ HasConjugates τ w ∧
      (∀ i, τ (v i) = germMap K (fun n ↦ i.1 (y (φ n) i.2))) ∧
      (∀ i, τ (w i) = germMap K (fun n ↦ i.1 (z (φ n) i.2))) := by
  let x (n : ℕ) : D ⊕ ((K ≃ₐ[ℚ] K) × Y ⊕ (K ≃ₐ[ℚ] K) × Z) → K :=
    Sum.elim (fun j ↦ (a n j : K))
      (Sum.elim (fun i ↦ i.1 (y n i.2)) (fun i ↦ i.1 (z n i.2)))
  obtain ⟨φ,hφ,M,_,_,τ,X,hX⟩ := stabilize_field x
  let u (j : D) := X (.inl j)
  let v := fun i ↦ X (.inr (.inl i))
  let w := fun i ↦ X (.inr (.inr i))
  have hu (j) : τ (u j) = germMap K (fun n ↦ (a (φ n) j : K)) := hX _
  refine ⟨φ,hφ,M,_,_,τ,u,v,w,?_,?_,hu,
    all_conjugates τ (x := y ∘ φ) (fun i ↦ hX _),
    all_conjugates τ (x := z ∘ φ) (fun i ↦ hX _), fun i ↦ hX _, fun i ↦ hX _⟩
  · intro h
    have he : ∀ᶠ n in atTop, ∀ j, (a (φ n) j : K) = 0 := by
      rw [eventually_all]
      intro j
      have e := hu j
      rw [h, Pi.zero_apply, map_zero, ← map_zero (germMap K)] at e
      exact germMap_eq.mp e.symm
    obtain ⟨n,hn⟩ := he.exists
    exact ha _ (funext fun j ↦ by exact_mod_cast hn j)
  · intro σ j
    rw [hu]
    exact Germ.coe_eq.mpr (.of_forall fun n ↦ map_intCast σ (a (φ n) j))

/-- The common witness from both degree lists. The independent coordinate
basis B is chosen only after this witness, in the universal last clause. -/
theorem filtered_plane (ι : K →+* ℂ) {τ : M →ₐ[K] SeqGerm K}
    {y : Y → M} {z : Z → M} {a : D → M} {u : ℕ → D → K}
    {b : D → ℝ} {H : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hy : HasConjugates τ y) (hz : HasConjugates τ z) (hne : a ≠ 0)
    (ha : ∀ (σ : K ≃ₐ[ℚ] K) j, conjugateGerm σ (τ (a j)) = τ (a j))
    (hu : ∀ j, τ (a j) = germMap K (fun n ↦ u n j))
    (hb : ∀ j, Tendsto (fun n ↦ ι (u n j) / H n) atTop (𝓝 (b j : ℂ)))
    {D₁ U₁ : ℕ} (p : DegreeStages (Fintype.card Y) D₁ (Fintype.card D) δ)
    (q : DegreeStages (Fintype.card Z) U₁ (Fintype.card D) δ) :
    ∃ i < Fintype.card D, ∃ r c : ℕ, 0 < r ∧ r+c = Fintype.card D ∧
    ∃ (W : Matrix (Fin c) D M) (w : ℕ → Matrix (Fin c) D K)
      (m : MovingChart τ W w a u (Fin r)),
      let A₀ := biSpan K y z (p.low i) (q.low i)
      let A := biSpan K y z (p.low (i+1)) (q.low (i+1))
      let A' := biSpan K y z (p.mid i) (q.mid i)
      let ℓ := finrank K (blockSpace a A)
      Represents τ W w ∧ (∀ j, W.row j ∈ relations a A₀) ∧
      LinearIndependent M W.row ∧ span M (Set.range W.row) = relationSpan a A₀ ∧
      relationSpan a A₀ = relationSpan a A ∧
      LinearIndependent ℝ m.L.col ∧ m.L *ᵥ (b ∘ freeRows m.e) = b ∧
      (∃ ψ : blockSpace a A →ₗ[K] (Fin r → M), Function.Injective ψ ∧
        ∀ v : D → A, ψ ((blockSum a A).rangeRestrict v) =
          (fun j ↦ (v j : M)) ᵥ* kernelChart W m.e) ∧
      r*finrank K A' ≤ r*finrank K A ∧ r*finrank K A ≤ ℓ ∧
      (ℓ : ℝ) ≤ (1+δ)*r*finrank K A' ∧
      ∀ B : Fin r → D, (m.L.submatrix B id).det ≠ 0 →
        Function.Injective (blockSum (a ∘ B) A) := by
  obtain ⟨i,hi,hplateau⟩ := plateau_stages (K := K) hne y z p q
  let A₀ := biSpan K y z (p.low i) (q.low i)
  let A := biSpan K y z (p.low (i+1)) (q.low (i+1))
  let c := finrank M (relationSpan a A₀)
  let r := Fintype.card D - c
  have hc : c < Fintype.card D := relationSpan_lt hne _
  have hr : r + c = Fintype.card D := Nat.sub_add_cancel hc.le
  obtain ⟨W,hW,hli,hs⟩ := relation_rows a A₀
  obtain ⟨w,hw⟩ := represents_exists τ W
  obtain ⟨m⟩ := moving_chart (R := Fin r) ι hy hz ha hu hW hli hs hw
    (by simpa only [Fintype.card_fin] using hr)
  refine ⟨i,hi,r,c,Nat.sub_pos_of_lt hc,hr,W,w,m,hw,hW,hli,hs,hplateau,
    limit_columns m.identity,m.limit_point ι hb,?_,?_⟩
  · have hk (j) : (kernelChart W m.e).col j ∈ commonKernel (relationSpan a A) := by
      rw [← hs.trans hplateau, commonKernel_matrix]
      exact kernelChart_eq W _ m.pivot j
    exact lift hk (kernelChart_reconstruct W _ m.pivot (funext fun i ↦ (hW i).2))
  · have h := blocks m.pivot hW (hs.trans hplateau) (by simpa only [Fintype.card_fin] using hc.le)
      (show p.mid i ≤ p.low (i+1) by rw [p.next]; omega)
      (show q.mid i ≤ q.low (i+1) by rw [q.next]; omega)
      (stage_bound K y z hδ p q i)
    simp only [Fintype.card_fin] at h
    exact ⟨h.1,h.2.1,h.2.2.1,fun B hB ↦ h.2.2.2 B (m.limit_basis ι hB)⟩

end OrbitProof
