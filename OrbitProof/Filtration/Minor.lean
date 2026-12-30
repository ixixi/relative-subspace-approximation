module

public import OrbitProof.Filtration.Blocks
public import OrbitProof.Filtration.Evaluation

/-! Finite operations on representatives of germs. The maximal minor is
chosen on a subsequence, and the corresponding chart is defined over M. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Matrix

variable {K M D R I : Type} [Field K] [Field M] [Algebra K M]
  [Fintype D] [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]

def Represents (τ : M →ₐ[K] SeqGerm K) (W : Matrix I D M) (w : ℕ → Matrix I D K) : Prop :=
  ∀ i j, τ (W i j) = germMap K (fun n ↦ w n i j)

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem represents_exists (τ : M →ₐ[K] SeqGerm K) (W : Matrix I D M) :
    ∃ w : ℕ → Matrix I D K, Represents τ W w := by
  choose f hf using fun i j ↦ germ_rep (τ (W i j))
  exact ⟨fun n ↦ Matrix.of (fun i j ↦ f i j n), fun i j ↦ (hf i j).symm⟩

variable {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M} {w : ℕ → Matrix I D K}

omit [Fintype D] in
theorem Represents.minor (hw : Represents τ W w) (f : I → D) :
    τ (W.submatrix id f).det = germMap K (fun n ↦ ((w n).submatrix id f).det) := by
  let H : Matrix I I (ℕ → K) := Matrix.of fun i j n ↦ w n i (f j)
  have he : (fun n ↦ ((w n).submatrix id f).det) = H.det := by
    ext n
    exact ((Pi.evalRingHom (fun _ : ℕ ↦ K) n).map_det H).symm
  rw [he]
  change τ.toRingHom _ = (germMap K).toRingHom _
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  exact Matrix.ext fun i j ↦ hw i (f j)

omit [DecidableEq I] [Fintype I] in
theorem Represents.mulVec (hw : Represents τ W w) {x : D → M} {u : ℕ → D → K}
    (hx : ∀ j, τ (x j) = germMap K (fun n ↦ u n j)) (i : I) :
    τ ((W *ᵥ x) i) = germMap K (fun n ↦ (w n *ᵥ u n) i) := by
  have he : (fun n ↦ (w n *ᵥ u n) i) =
      ∑ j, (fun n ↦ w n i j) * (fun n ↦ u n j) := by
    ext n; simp [mulVec_apply_eq_sum, Finset.sum_apply]
  rw [he, mulVec_apply_eq_sum]
  simp only [map_sum, map_mul, hw i, hx]

omit [DecidableEq I] in
theorem Represents.mulVec_zero (hw : Represents τ W w) {x : D → M} {u : ℕ → D → K}
    (hx : ∀ j, τ (x j) = germMap K (fun n ↦ u n j)) (he : W *ᵥ x = 0) :
    ∀ᶠ n in atTop, w n *ᵥ u n = 0 := by
  simp only [funext_iff, eventually_all]
  intro i
  apply germMap_eq.mp
  rw [← hw.mulVec hx, he]
  exact (map_zero τ).trans (map_zero (germMap K)).symm

omit [Fintype D] [Fintype R] in
theorem Represents.chart (hw : Represents τ W w) (e : R ⊕ I ≃ D)
    (he : (pivotMinor W e).det ≠ 0) :
    Represents τ (kernelChart W e) (fun n ↦ kernelChart (w n) e) := by
  intro j r
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | inl k =>
    change τ (kernelChart W e (freeRows e k) r) =
      germMap K (fun n ↦ kernelChart (w n) e (freeRows e k) r)
    by_cases hk : k = r <;> simp [kernelChart_free, one_apply, hk, ← Pi.one_def, ← Pi.zero_def]
  | inr k =>
    let f := Function.update (depRows e) k (freeRows e r)
    have hdet := hw.minor (depRows e)
    have hinv : τ (pivotMinor W e).det⁻¹ = germMap K (fun n ↦ (pivotMinor (w n) e).det⁻¹) := by
      apply ((IsUnit.mk0 _ he).map τ).mul_right_inj.mp
      rw [← map_mul, mul_inv_cancel₀ he, map_one, hdet, ← map_mul, ← map_one (germMap K)]
      exact germMap_eq.mpr ((eventual_ne τ hdet he).mono fun n hn ↦ (mul_inv_cancel₀ hn).symm)
    change τ (kernelChart W e (depRows e k) r) =
      germMap K (fun n ↦ kernelChart (w n) e (depRows e k) r)
    simp only [kernelChart_dep, cramer_minor, map_neg, map_mul, hinv, hw.minor]
    rw [← map_mul, ← map_neg]; rfl

omit [Fintype D] [Fintype R] in
theorem chart_bound (ι : K →+* ℂ) {A : Matrix I D K} {e : R ⊕ I ≃ D}
    (he : (pivotMinor A e).det ≠ 0)
    (hm : ∀ f : I → D, ‖ι (A.submatrix id f).det‖ ≤ ‖ι (pivotMinor A e).det‖)
    (j : D) (r : R) : ‖ι (kernelChart A e j r)‖ ≤ 1 := by
  obtain ⟨k,rfl⟩ := e.surjective j
  cases k with
  | inl k =>
    change ‖ι (kernelChart A e (freeRows e k) r)‖ ≤ 1
    rw [kernelChart_free, one_apply]; split <;> simp
  | inr k =>
    change ‖ι (kernelChart A e (depRows e k) r)‖ ≤ 1
    rw [kernelChart_dep, cramer_minor, map_neg, map_mul, map_inv₀, norm_neg, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr ((map_ne_zero ι).mpr he)), mul_one]
    exact hm _

omit [DecidableEq R] in
theorem maximal_minor (ι : K →+* ℂ) (hW : LinearIndependent M W.row)
    (hw : Represents τ W w) (hc : Fintype.card R + Fintype.card I = Fintype.card D) :
    ∃ e : R ⊕ I ≃ D, (pivotMinor W e).det ≠ 0 ∧
      ∃ᶠ n in atTop, (pivotMinor (w n) e).det ≠ 0 ∧
        ∀ f : I → D, ‖ι ((w n).submatrix id f).det‖ ≤ ‖ι (pivotMinor (w n) e).det‖ := by
  classical
  obtain ⟨f,hf⟩ := exists_full_minor hW
  let : Nonempty (I → D) := ⟨f⟩
  have hmax : ∀ᶠ n in atTop, ∃ g : I → D, ((w n).submatrix id g).det ≠ 0 ∧
      ∀ k : I → D, ‖ι ((w n).submatrix id k).det‖ ≤ ‖ι ((w n).submatrix id g).det‖ := by
    filter_upwards [eventual_ne τ (hw.minor f) hf] with n hn
    obtain ⟨g,-,hg⟩ := Finset.exists_max_image Finset.univ
      (fun k : I → D ↦ ‖ι ((w n).submatrix id k).det‖) Finset.univ_nonempty
    refine ⟨g, ?_, fun k ↦ hg k (Finset.mem_univ _)⟩
    intro he
    have h := hg f (Finset.mem_univ _)
    simp [he, hn] at h
  obtain ⟨g,hg⟩ := frequently_exists.mp hmax.frequently
  have hne : (W.submatrix id g).det ≠ 0 := by
    intro h
    have hz := hw.minor g
    rw [h, map_zero, ← map_zero (germMap K)] at hz
    exact (hg.mono (fun n hn ↦ hn.1)) ((germMap_eq.mp hz.symm).mono fun n e he ↦ he e)
  obtain ⟨e,he⟩ := complete_minor (minor_injective hne) hc
  refine ⟨e, ?_⟩
  simpa only [pivotMinor, he] using And.intro hne hg

end OrbitProof
