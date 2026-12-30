module

public import OrbitProof.Pivot.MovingRate
public import OrbitProof.Pivot.Represent
public import OrbitProof.Filtration.Plane

/-!
# Rank loss on the actual moving chart

The relations are exactly those of the low filtered space. The normalized
point and the comparison sequence are constructed from the chart, and the
integer coordinate vector has no role in the polynomial variables.
-/

@[expose] public noncomputable section

open Matrix Filter Topology TensorProduct NumberField Asymptotics

namespace OrbitProof

namespace MovingChart

variable {K : IntermediateField ℚ ℂ} {I J D M : Type} [Field M] [Algebra K M]
  [Fintype D] [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]
  {τ : M →ₐ[K] SeqGerm K} {W : Matrix J D M} {w : ℕ → Matrix J D K}
  {a : D → M} {u : ℕ → D → K} (m : MovingChart τ W w a u I)

def complexChart (n : ℕ) : Matrix D I ℂ :=
  (kernelChart (w (m.φ n)) m.e).map K.val.toRingHom

def complexRows (n : ℕ) : Matrix J D ℂ :=
  (w (m.φ n)).map K.val.toRingHom

omit [Fintype D] in
theorem chart_id (n : ℕ) :
    (m.complexChart n).submatrix (freeRows m.e) id = 1 := by
  change ((kernelChart (w (m.φ n)) m.e).submatrix _ id).map K.val.toRingHom = _
  rw [kernelChart_id]
  exact K.val.toRingHom.mapMatrix.map_one

theorem chart_kernel (n : ℕ) : m.complexRows n * m.complexChart n = 0 := by
  unfold complexRows complexChart
  rw [← Matrix.map_mul, kernelChart_mul _ _ (m.pivot_at n)]
  ext; simp

omit [Fintype D] in
theorem chart_minor (n : ℕ) : (pivotMinor (m.complexRows n) m.e).det ≠ 0 := by
  change (K.val.toRingHom.mapMatrix (pivotMinor (w (m.φ n)) m.e)).det ≠ 0
  rw [← RingHom.map_det]
  exact fun he => m.pivot_at n (K.val.injective (he.trans (map_zero K.val.toRingHom).symm))

omit [Fintype D] in
theorem chart_bound (n : ℕ) (i : D) (j : I) : ‖m.complexChart n i j‖ ≤ 1 := by
  change ‖K.val.toRingHom (kernelChart (w (m.φ n)) m.e i j)‖ ≤ 1
  rw [← m.eval, rational_eval, Complex.norm_real, Real.norm_eq_abs]
  exact m.bound n i j

/-- The normalized vector is formed only from the free coordinates. -/
def freePoint (x : ℕ → D → ℤ) (n : ℕ) : I → ℂ :=
  (vecHeight (x n) : ℂ)⁻¹ • (fun i => (x n (freeRows m.e i) : ℂ))

theorem chart_point (x : ℕ → D → ℤ) (n : ℕ)
    (hx : ∀ d, (u (m.φ n) d : ℂ) = (x n d : ℂ)) :
    m.complexChart n *ᵥ m.freePoint x n =
      (vecHeight (x n) : ℂ)⁻¹ • (fun d => (x n d : ℂ)) := by
  unfold freePoint
  rw [mulVec_smul]
  congr 1
  funext d
  have h := congrArg K.val.toRingHom (congrFun (m.point n) d)
  rw [RingHom.map_mulVec] at h
  change (m.complexChart n *ᵥ (fun i => (u (m.φ n) (freeRows m.e i) : ℂ))) d =
    (u (m.φ n) d : ℂ) at h
  simpa only [hx] using h

end MovingChart

/-- The loss in the exponent is uniform. The input η is chosen before the
large auxiliary block, the low relations, the chart and the tested rows. -/
theorem ScalarBound.exclude_moving {Ω : IntermediateField k ℂ} (hs : ScalarBound Ω)
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (Y : Type) [Fintype Y] (dmax m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (Z I J D M : Type) [Fintype Z] [Fintype I] [Fintype J] [Fintype D]
      [DecidableEq I] [DecidableEq J] [Field M] [Algebra K M]
      (τ : M →ₐ[K] SeqGerm K) (W : Matrix J D M) (w : ℕ → Matrix J D K)
      (a : D → M) (u : ℕ → D → K) (g : MovingChart τ W w a u I)
      (d t l p : ℕ) (y₀ : Y → M) (z₀ : Z → M) (y : ℕ → Y → K) (z : ℕ → Z → K)
      (N : ℕ → ℝ) (x : ℕ → D → ℤ) (weight : I → ℝ)
      (b : ℕ → ℂ) (P : ℕ → Matrix I D (Ω ⊗[k] ℂ)) (P₀ : Matrix I D (Ω ⊗[k] ℂ)),
      Fintype.card I * d + Fintype.card J * l ≤ dmax →
      (∀ i, τ (y₀ i) = germMap K (fun n => y n i)) →
      (∀ j, τ (z₀ j) = germMap K (fun n => z n j)) →
      Represents τ W w →
      (∀ j d, W j d ∈ biSpan K y₀ z₀ l p) →
      Tendsto N atTop atTop →
      (∀ᶠ n in atTop, 0 < vecHeight (x n) ∧ N n - 1 ≤ Real.log (vecHeight (x n))) →
      (∀ᶠ n in atTop, ∀ d, (u (g.φ n) d : ℂ) = (x n d : ℂ)) →
      (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y (g.φ n) i : ℂ) ≤ η * N n) →
      (∀ j, IsAux m N (fun n => (z (g.φ n) j : ℂ))) →
      (∀ i j, TensorPolynomial (fun n => Sum.elim (y (g.φ n)) (z (g.φ n))) d t
        (fun n => P n i j)) →
      (∀ᶠ n in atTop, b n ≠ 0) →
      (∀ i j, TensorTendsto (fun n => normalizeRight (P n) (b n) i j) (P₀ i j)) →
      (∀ i, δ ≤ weight i) →
      (∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ‖((P n).map (tensorValue Ω) *ᵥ (fun d => (x n d : ℂ))) i‖ ≤
          ‖b n‖ * Real.exp ((1 - weight i + ε) * N n)) →
      (P₀ * rightMatrix k Ω (g.L.map Complex.ofReal)).det = 0 := by
  obtain ⟨η, hη, he⟩ := hs.exclude_block K Y dmax m hm δ hδ
  refine ⟨η, hη, ?_⟩
  intro Z I J D M _ _ _ _ _ _ _ _ τ W w a u g d t l p y₀ z₀ y z N x weight b P P₀
    hdeg hy₀ hz₀ hw hW hN hH hx hy hz hp hb hlim hwt hres
  have hpt : ∀ᶠ n in atTop, g.complexChart n *ᵥ g.freePoint x n =
      (vecHeight (x n) : ℂ)⁻¹ • (fun d => (x n d : ℂ)) :=
    hx.mono fun n hn => g.chart_point x n hn
  obtain ⟨r, hr, hres'⟩ := normalized_rate (P := fun n => (P n).map (tensorValue Ω))
    hwt hN hH hb hres
  refine he Z I J D g.e 1 d t l p N r (y ∘ g.φ) (z ∘ g.φ) b P P₀
    g.complexRows g.complexChart (g.L.map Complex.ofReal) (g.freePoint x)
    hdeg hN hr hy hz hp ?_ hb
    (Eventually.of_forall g.chart_id) (Eventually.of_forall g.chart_kernel)
    (Eventually.of_forall g.chart_minor) (g.limit_at K.val.toRingHom) hlim
    (Eventually.of_forall g.chart_bound) ?_ ?_
  · intro i j
    exact TensorPolynomial.of_mem_biSpan τ hy₀ hz₀ (hw i j) (hW i j) g.mono
  · filter_upwards [hpt, hH] with n hn h'
    rw [hn, norm_intVec_scaled h'.1]
  · filter_upwards [hpt] with n hn
    rw [hn]
    exact hres' n

end OrbitProof
