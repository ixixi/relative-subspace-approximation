module

public import OrbitProof.Filtration.Limit
public import OrbitProof.Filtration.ColumnBasis

/-! The common plane, chosen before the test bases and the infinite places. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Matrix Module Submodule
open scoped Topology

variable {D R I J Y Z K M : Type} [Field K] [Field M] [Algebra K M]
  [Fintype D] [Fintype R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq R]
  [Fintype Y] [Fintype Z]

omit [DecidableEq I] in
theorem tail_inclusion {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M} {w : ℕ → Matrix I D K}
    {V : Matrix J D M} {v : ℕ → Matrix J D K}
    (hw : Represents τ W w) (hv : Represents τ V v)
    (hs : span M (Set.range V.row) ≤ span M (Set.range W.row)) :
    ∀ᶠ n in atTop, ∀ x, w n *ᵥ x = 0 → v n *ᵥ x = 0 := by
  have h (j : J) : V.row j ∈ LinearMap.range W.vecMulLinear := by
    rw [range_vecMulLinear]
    exact hs (subset_span (Set.mem_range_self j))
  choose c hc using h
  choose f hf using fun j i ↦ germ_rep (τ (c j i))
  have hall : ∀ᶠ n in atTop, ∀ j, (v n).row j = (fun i ↦ f j i n) ᵥ* (w n) := by
    simp only [eventually_all, funext_iff]
    intro j d
    have hw' : Represents τ Wᵀ (fun n ↦ (w n)ᵀ) := fun d i ↦ hw i d
    have hτ := hw'.mulVec (u := fun n i ↦ f j i n) (x := c j)
      (fun i ↦ (hf j i).symm) d
    rw [mulVec_transpose, show c j ᵥ* W = V.row j from hc j] at hτ
    simp_rw [mulVec_transpose] at hτ
    exact germMap_eq.mp ((hv j d).symm.trans hτ)
  filter_upwards [hall] with n hn x hx
  ext j
  change (v n).row j ⬝ᵥ x = 0
  rw [hn, ← dotProduct_mulVec, hx, dotProduct_zero]

omit [DecidableEq I] in
theorem tail_equivalence {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M} {w : ℕ → Matrix I D K}
    {V : Matrix J D M} {v : ℕ → Matrix J D K}
    (hw : Represents τ W w) (hv : Represents τ V v)
    (hs : span M (Set.range V.row) = span M (Set.range W.row)) :
    ∀ᶠ n in atTop, ∀ x, w n *ᵥ x = 0 ↔ v n *ᵥ x = 0 := by
  filter_upwards [tail_inclusion hw hv hs.le, tail_inclusion hv hw hs.ge] with n h g x
  exact ⟨h x, g x⟩

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem rational_eval [CharZero K] (q : ℚ) (ι : K →+* ℂ) :
    ι (algebraMap ℚ K q) = ((q : ℝ) : ℂ) := by simp

variable [CharZero K]

/-- Output for one choice of the low rows. The limit plane is represented
by the columns of L, not by the moving rational columns q(n). -/
structure MovingChart (τ : M →ₐ[K] SeqGerm K) (W : Matrix I D M) (w : ℕ → Matrix I D K)
    (a : D → M) (u : ℕ → D → K) (R : Type) [Fintype R] [DecidableEq R] where
  e : R ⊕ I ≃ D
  pivot : (pivotMinor W e).det ≠ 0
  φ : ℕ → ℕ
  mono : StrictMono φ
  q : ℕ → Matrix D R ℚ
  L : Matrix D R ℝ
  pivot_at : ∀ n, (pivotMinor (w (φ n)) e).det ≠ 0
  eval : ∀ n j r, algebraMap ℚ K (q n j r) = kernelChart (w (φ n)) e j r
  bound : ∀ n j r, |(q n j r : ℝ)| ≤ 1
  tendsto : ∀ j r, Tendsto (fun n ↦ (q n j r : ℝ)) atTop (𝓝 (L j r))
  identity : L.submatrix (freeRows e) id = 1
  point : ∀ n, kernelChart (w (φ n)) e *ᵥ (u (φ n) ∘ freeRows e) = u (φ n)
  vanish : ∀ j, a j = 0 → ∀ r, L j r = 0
  represents : Represents τ (kernelChart W e) (fun n ↦ kernelChart (w n) e)

variable {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M} {w : ℕ → Matrix I D K}
    {y : Y → M} {z : Z → M} {l p : ℕ} {a : D → M} {u : ℕ → D → K}

theorem moving_chart [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (ι : K →+* ℂ) (hy : HasConjugates τ y) (hz : HasConjugates τ z)
    (ha : ∀ (σ : K ≃ₐ[ℚ] K) j, conjugateGerm σ (τ (a j)) = τ (a j))
    (hu : ∀ j, τ (a j) = germMap K (fun n ↦ u n j))
    (hW : ∀ i, W.row i ∈ relations a (biSpan K y z l p))
    (hli : LinearIndependent M W.row)
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z l p))
    (hw : Represents τ W w) (hc : Fintype.card R + Fintype.card I = Fintype.card D) :
    Nonempty (MovingChart τ W w a u R) := by
  classical
  obtain ⟨e,he,hm⟩ := maximal_minor ι hli hw hc
  let C (n) := kernelChart (w n) e
  have hr := rational_chart hy hz ha hW hspan hw he
  have hpoint := hw.mulVec_zero hu (show W *ᵥ a = 0 from funext fun i ↦ (hW i).2)
  have hzero : ∀ᶠ n in atTop, ∀ j, a j = 0 → ∀ r, C n j r = 0 := by
    have hzero' : ∀ᶠ n in atTop, ∀ j r, a j = 0 → C n j r = 0 := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro r
      by_cases hj : a j = 0
      · have hs : Pi.single j (1 : M) ∈ span M (Set.range W.row) := by
          rw [hspan]
          apply subset_span
          refine ⟨fun d ↦ ?_, by simp [hj]⟩
          by_cases hd : d = j
          · simpa [hd] using biSpan_one K y z l p
          · simp [hd]
        have hrep := hw.chart e he j r
        rw [kernelChart_zero W e he j hs r, map_zero, ← map_zero (germMap K)] at hrep
        exact (germMap_eq.mp hrep.symm).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ (hj h).elim
    exact hzero'.mono fun n h j hj r ↦ h j r hj
  obtain ⟨φ,hφ,hgood⟩ := extraction_of_frequently_atTop
    (hm.and_eventually (hr.and (hpoint.and hzero)))
  choose q hq using fun n ↦ (hgood n).2.1
  have hb (n j r) : |(q n j r : ℝ)| ≤ 1 := by
    have h := chart_bound ι (hgood n).1.1 (hgood n).1.2 j r
    rw [← hq, rational_eval, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  let T (n : ℕ) (j : D) (r : R) : ℝ := q n j r
  have ht (n : ℕ) : T n ∈ Set.Icc (fun _ _ ↦ (-1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) :=
    ⟨fun j r ↦ (abs_le.mp (hb n j r)).1, fun j r ↦ (abs_le.mp (hb n j r)).2⟩
  obtain ⟨L,-,ψ,hψ,hL⟩ := isCompact_Icc.tendsto_subseq ht
  have hlim (j r) : Tendsto (fun n ↦ (q (ψ n) j r : ℝ)) atTop (𝓝 (L j r)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL j) r
  refine ⟨⟨e, he, φ ∘ ψ, hφ.comp hψ, fun n ↦ Matrix.of (q (ψ n)), Matrix.of L,
    fun n ↦ (hgood (ψ n)).1.1, fun n ↦ hq (ψ n), fun n ↦ hb (ψ n), hlim, ?_,
    fun n ↦ kernelChart_reconstruct _ _ (hgood (ψ n)).1.1 (hgood (ψ n)).2.2.1,
    ?_, hw.chart e he⟩⟩
  · ext i r
    apply tendsto_nhds_unique (hlim (freeRows e i) r)
    apply tendsto_nhds_of_eventually_eq
    exact .of_forall fun n ↦ by
      have h := hq (ψ n) (freeRows e i) r
      rw [kernelChart_free, one_apply] at h
      rw [one_apply]
      apply Complex.ofReal_injective
      by_cases hir : i = r <;> simpa [hir, rational_eval] using congrArg ι h
  · intro j hj r
    apply tendsto_nhds_unique (hlim j r)
    apply tendsto_nhds_of_eventually_eq
    exact .of_forall fun n ↦ by
      have h := (hq (ψ n) j r).trans ((hgood (ψ n)).2.2.2 j hj r)
      apply Complex.ofReal_injective
      simpa [rational_eval] using congrArg ι h

namespace MovingChart

variable (m : MovingChart τ W w a u R)

omit [Fintype D] in
theorem limit_at (ι : K →+* ℂ) (j : D) (r : R) :
    Tendsto (fun n ↦ ι (kernelChart (w (m.φ n)) m.e j r)) atTop (𝓝 (m.L j r : ℂ)) := by
  simp_rw [← m.eval, rational_eval]
  exact (m.tendsto j r).ofReal

omit [Fintype D] in
theorem limit_basis (ι : K →+* ℂ) {B : R → D} (hB : (m.L.submatrix B id).det ≠ 0) :
    IsUnit ((kernelChart W m.e).submatrix B id) :=
  minor_of_limit (m.represents.subseq m.mono) ι (m.limit_at ι) hB

omit [Fintype D] in
theorem limit_point (ι : K →+* ℂ) {b : D → ℝ} {H : ℕ → ℝ}
    (ha : ∀ j, Tendsto (fun n ↦ ι (u n j) / H n) atTop (𝓝 (b j : ℂ))) :
    m.L *ᵥ (b ∘ freeRows m.e) = b :=
  limit_reconstruct (a := u ∘ m.φ) (H := H ∘ m.φ) ι (m.limit_at ι)
    (fun j ↦ (ha j).comp m.mono.tendsto_atTop) (.of_forall m.point)

end MovingChart
end OrbitProof
