module

public import OrbitProof.Pivot.Tensor
public import OrbitProof.Filtration.Stabilize
public import OrbitProof.Filtration.Lift

/-!
# Applying the descended chart map to a block basis

The expansion in the block basis is formed over the number field. The chart
coordinates and the ordinary scalar values use exactly the same coefficients.
We take a common tail only for the finitely many equalities used here.
-/

@[expose] public noncomputable section

open Module Matrix Filter TensorProduct Topology Asymptotics

namespace OrbitProof

variable {K M D I J L W A F : Type} [Field K] [Field M] [Algebra K M]
  [Fintype D] [Fintype I] [Fintype J]

theorem blockExpansion {a : D → M} {H : Submodule K M} {C : Matrix D I M} {x : I → M}
    (hC : ∀ t, C.col t ∈ commonKernel (relationSpan a H)) (ha : C *ᵥ x = a)
    (B : Basis J K (blockSpace a H)) (r : J → D) (u : J → H)
    (hB : ∀ j, (B j : M) = (u j : M) * a (r j)) (v : L → H) :
    ∃ q : D → L → J → K, ∀ d l,
      (∑ j, q d l j • ((u j : M) * a (r j)) = (v l : M) * a d) ∧
      ∀ t, ∑ j, q d l j • ((u j : M) * C (r j) t) = (v l : M) * C d t := by
  classical
  obtain ⟨ψ, -, hψ⟩ := lift hC ha
  let block (d : D) (z : H) : blockSpace a H := ⟨(z : M) * a d, block_mem a d z.property⟩
  have hs (d : D) (z : H) (t : I) : ψ (block d z) t = (z : M) * C d t := by
    have he : (blockSum a H).rangeRestrict (Pi.single d z) = block d z :=
      Subtype.ext (block_single ..)
    have hh : (fun i => (((Pi.single d z : D → H) i) : M)) = Pi.single d (z : M) := by
      funext i
      by_cases hi : i = d <;> simp [hi]
    rw [← he, hψ, hh, single_vecMul]
    rfl
  have he (j : J) : B j = block (r j) (u j) := Subtype.ext (hB j)
  refine ⟨fun d l j => B.repr (block d (v l)) j, fun d l => ⟨?_, ?_⟩⟩
  · have h := congrArg (blockSpace a H).subtype (B.sum_repr (block d (v l)))
    simp only [map_sum, map_smul, Submodule.subtype_apply, hB] at h
    exact h
  · intro t
    have h := congrFun (congrArg ψ (B.sum_repr (block d (v l)))) t
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, he, hs] at h
    exact h

theorem evalBlockExpansion (τ : M →ₐ[K] SeqGerm K) [Field F] [Algebra F ℂ]
    (ι : K →+* F) (p : J → K) {u : J → M} {u' : J → ℕ → K} {z : M} {z' : ℕ → K}
    (hu : ∀ j, τ (u j) = germMap K (u' j)) (hz : τ z = germMap K z')
    (hp : ∑ j, p j • u j = z) :
    ∀ᶠ n in atTop, ∑ j, ι (p j) • (algebraMap F ℂ (ι (u' j n))) = algebraMap F ℂ (ι (z' n)) := by
  have he : germMap K (∑ j, p j • u' j) = germMap K z' := by
    simpa only [map_sum, map_smul, hu, hz] using congrArg τ hp
  filter_upwards [germMap_eq.mp he] with n hn
  rw [← hn]
  simp [Finset.sum_apply, Algebra.smul_def]

theorem blockExpansion_atPlace [Fintype L] [Field F] [Algebra F ℂ]
    (τ : M →ₐ[K] SeqGerm K) (ι : K →+* F)
    {a : D → M} {H : Submodule K M} {C : Matrix D I M} {x : I → M}
    (hC : ∀ t, C.col t ∈ commonKernel (relationSpan a H)) (ha : C *ᵥ x = a)
    (B : Basis J K (blockSpace a H)) (r : J → D) (u : J → H)
    (hB : ∀ j, (B j : M) = (u j : M) * a (r j)) (v : L → H)
    {u' : J → ℕ → K} {v' : L → ℕ → K} {a' : D → ℕ → K} {C' : ℕ → Matrix D I K}
    (hu : ∀ j, τ (u j) = germMap K (u' j)) (hv : ∀ l, τ (v l) = germMap K (v' l))
    (ha' : ∀ d, τ (a d) = germMap K (a' d))
    (hC' : ∀ d t, τ (C d t) = germMap K (fun n => C' n d t)) :
    let σ := (algebraMap F ℂ).comp ι
    ∃ q : D → L → J → F, ∀ᶠ n in atTop, ∀ d l,
      (∑ j, q d l j • (σ (u' j n) * σ (a' (r j) n)) = σ (v' l n) * σ (a' d n)) ∧
      ∀ t, ∑ j, q d l j • (σ (u' j n) * σ (C' n (r j) t)) =
        σ (v' l n) * σ (C' n d t) := by
  obtain ⟨q, hq⟩ := blockExpansion hC ha B r u hB v
  refine ⟨fun d l j => ι (q d l j), eventually_all.mpr fun d => eventually_all.mpr fun l => ?_⟩
  apply Filter.Eventually.and
  · have h := evalBlockExpansion τ ι (q d l) (u' := fun j => u' j * a' (r j))
      (z' := v' l * a' d) (fun j => by rw [map_mul, hu, ha', map_mul])
      (by rw [map_mul, hv, ha', map_mul]) (hq d l).1
    simpa only [Pi.mul_apply, map_mul, RingHom.comp_apply] using h
  · refine eventually_all.mpr fun t => ?_
    have h := evalBlockExpansion τ ι (q d l)
      (u' := fun j => u' j * fun n => C' n (r j) t) (z' := v' l * fun n => C' n d t)
      (fun j => by rw [map_mul, hu, hC', map_mul]) (by rw [map_mul, hv, hC', map_mul])
      ((hq d l).2 t)
    simpa only [Pi.mul_apply, map_mul, RingHom.comp_apply] using h


variable {Ω : Type} [Field F] [Algebra F ℂ] [Field Ω] [Algebra F Ω]
  [Fintype L] [Fintype A]

/-- Apply the expansion in the high space, then the block expansion, before
collecting any left coefficients. -/
theorem pivotOnBlocks [DecidableEq I] [DecidableEq J] [Fintype W] [DecidableEq W]
    [IsDomain (Ω ⊗[F] ℂ)]
    (e : Ω →ₐ[F] ℂ) (c : I → D → A → Ω) (f : I → D → A → ℕ → ℂ)
    (r : J → D) (u : J → ℕ → ℂ) (v : L → ℕ → ℂ) {w : W → ℕ → ℂ}
    (S : Scales F w) (x : D → ℕ → ℂ) (C : ℕ → Matrix D I ℂ)
    (p : I → W → D → A → L → F) (q : D → L → J → F)
    (hp : ∀ᶠ n in atTop, ∀ i l d a, ∑ t, p i l d a t • v t n = w l n * f i d a n)
    (hq : ∀ᶠ n in atTop, ∀ d l,
      (∑ j, q d l j • (u j n * x (r j) n) = v l n * x d n) ∧
      ∀ t, ∑ j, q d l j • (u j n * C n (r j) t) = v l n * C n d t)
    {b : ℕ → ℂ} {C₀ : Matrix D I ℂ} {P₀ : Matrix I D (Ω ⊗[F] ℂ)}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hC : ∀ d i, Tendsto (fun n => C n d i) atTop (𝓝 (C₀ d i)))
    (hP : ∀ i d, TensorTendsto
      (fun n => normalizeRight (formalRows (k := F) c f n) (b n) i d) (P₀ i d))
    (hdet : (P₀ * rightMatrix F Ω C₀).det ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Q : Matrix (I × W) J Ω) (g : (I × W) ↪ J),
      (Q.submatrix id g).det ≠ 0 ∧ (replaceRows Q g).det ≠ 0 ∧
      (∀ i l, (fun n => b (φ n) * w l (φ n)) =O[atTop] (u (g (i,l)) ∘ φ)) ∧
      ∀ᶠ n in atTop, ∀ i l,
        ∑ j, e (Q (i,l) j) * (u j n * x (r j) n) =
          w l n * ∑ d, (∑ a, e (c i d a) * f i d a n) * x d n := by
  let z := fun i l d a j => ∑ t, p i l d a t * q d t j
  have hz := tensorRows e c f z r u w x C (by
    filter_upwards [hp, hq] with n hn hm
    intro i l d a
    exact composeExpansion (p i l d a) (q d) _ _ _ _ (hn i l d a)
      (fun t => (hm d t).1)) (by
    filter_upwards [hp, hq] with n hn hm
    intro i l d a t
    exact composeExpansion (p i l d a) (q d) _ _ _ _ (hn i l d a)
      (fun j => (hm d j).2 t))
  obtain ⟨φ, hφ, g, hminor, hdet', ho⟩ := pivot S r
    (P := fun n => formalRows (k := F) c f n) hb hC hP hdet hz.2
  exact ⟨φ, hφ, expandedRows c z, g, hminor, hdet', fun i l => (ho i l).2, hz.1⟩

end OrbitProof
