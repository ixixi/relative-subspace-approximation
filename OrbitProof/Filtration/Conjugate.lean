module

public import OrbitProof.Filtration.Minor

/-! Galois descent uses the conjugate variables, before passing to the limit.
It does not require an automorphism of the whole ambient germ ring over K. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Matrix Submodule

variable {K M D R I Y Z : Type} [Field K] [Field M] [Algebra K M] [CharZero K]
  [Fintype D] [Fintype R] [Fintype I] [DecidableEq I] [DecidableEq R]
  [Fintype Y] [Fintype Z]

def conjugateGerm (σ : K ≃ₐ[ℚ] K) : SeqGerm K →+* SeqGerm K where
  toFun x := x.map σ
  map_one' := by
    change Germ.ofFun (fun _ : ℕ ↦ σ 1) = Germ.ofFun (fun _ : ℕ ↦ (1 : K))
    simp
  map_mul' x y := by
    obtain ⟨u,rfl⟩ := germ_rep x
    obtain ⟨v,rfl⟩ := germ_rep y
    exact Germ.coe_eq.mpr (.of_forall fun n ↦ map_mul σ (u n) (v n))
  map_zero' := by
    change Germ.ofFun (fun _ : ℕ ↦ σ 0) = Germ.ofFun (fun _ : ℕ ↦ (0 : K))
    simp
  map_add' x y := by
    obtain ⟨u,rfl⟩ := germ_rep x
    obtain ⟨v,rfl⟩ := germ_rep y
    exact Germ.coe_eq.mpr (.of_forall fun n ↦ map_add σ (u n) (v n))

theorem conjugateGerm_const (σ : K ≃ₐ[ℚ] K) (c : K) :
    conjugateGerm σ (algebraMap K (SeqGerm K) c) =
      algebraMap K (SeqGerm K) (σ c) := by
  rw [← (germMap K).commutes, ← (germMap K).commutes]
  rfl

variable (τ : M →ₐ[K] SeqGerm K)

def HasConjugates (y : Y → M) : Prop :=
  ∀ σ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm Y, ∀ i, conjugateGerm σ (τ (y i)) = τ (y (e i))

omit [Fintype Y] in
theorem all_conjugates {x : ℕ → Y → K} {y : (K ≃ₐ[ℚ] K) × Y → M}
    (h : ∀ i, τ (y i) = germMap K (fun n ↦ i.1 (x n i.2))) :
    HasConjugates τ y := by
  intro σ
  refine ⟨(Equiv.mulLeft σ).prodCongr (Equiv.refl Y), fun i ↦ ?_⟩
  rw [h, h]
  rfl

variable {τ} {y : Y → M} {z : Z → M} {l p : ℕ}

theorem conjugate_biSpan (hy : HasConjugates τ y) (hz : HasConjugates τ z)
    (σ : K ≃ₐ[ℚ] K) {u : M} (hu : u ∈ biSpan K y z l p) :
    ∃ v ∈ biSpan K y z l p, τ v = conjugateGerm σ (τ u) := by
  obtain ⟨s,hs⟩ := hy σ
  obtain ⟨t,ht⟩ := hz σ
  induction hu using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨u,hu,eu⟩ := h₁
    obtain ⟨v,hv,ev⟩ := h₂
    exact ⟨u+v, add_mem hu hv, by simp [eu,ev]⟩
  | smul c x _ h =>
    obtain ⟨u,hu,eu⟩ := h
    exact ⟨σ c • u, smul_mem _ _ hu, by simp [Algebra.smul_def, eu, conjugateGerm_const]⟩
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨ha₁,ha₂⟩ := mem_exponentBox.mp ha
    let b := (a.1 ∘ s.symm, a.2 ∘ t.symm)
    refine ⟨biMon y z b, biMon_mem K y z ?_ ?_, ?_⟩
    · exact (s.symm.sum_comp a.1).trans_le ha₁
    · exact (t.symm.sum_comp a.2).trans_le ha₂
    simp only [biMon, map_mul, map_prod, map_pow, hs, ht]
    congr 1
    · rw [← Equiv.prod_comp s (fun i ↦ τ (y i) ^ b.1 i)]
      simp [b]
    · rw [← Equiv.prod_comp t (fun i ↦ τ (z i) ^ b.2 i)]
      simp [b]

variable {a : D → M} {W : Matrix I D M} {w : ℕ → Matrix I D K}
  {e : R ⊕ I ≃ D}

omit [DecidableEq I] [Fintype I] in
theorem conjugate_rows (hy : HasConjugates τ y) (hz : HasConjugates τ z)
    (ha : ∀ (σ : K ≃ₐ[ℚ] K) j, conjugateGerm σ (τ (a j)) = τ (a j))
    (hW : ∀ i, W.row i ∈ relations a (biSpan K y z l p)) (hw : Represents τ W w)
    (σ : K ≃ₐ[ℚ] K) :
    ∃ V : Matrix I D M, (∀ i, V.row i ∈ relations a (biSpan K y z l p)) ∧
      Represents τ V (fun n ↦ (w n).map σ) := by
  choose f hf he using fun i j ↦ conjugate_biSpan hy hz σ ((hW i).1 j)
  refine ⟨Matrix.of f, fun i ↦ ⟨hf i, ?_⟩, fun i j ↦ ?_⟩
  · apply τ.injective
    change τ (∑ j, f i j * a j) = _
    have r : ∑ j, (W.row i) j * a j = 0 := (hW i).2
    have h := congrArg (fun x ↦ conjugateGerm σ (τ x)) r
    simpa only [map_sum, map_mul, map_zero, he, ha] using h
  · change τ (f i j) = _
    rw [he]
    change conjugateGerm σ (τ (W i j)) = _
    rw [hw i j]; rfl

theorem rational_chart [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hy : HasConjugates τ y) (hz : HasConjugates τ z)
    (ha : ∀ (σ : K ≃ₐ[ℚ] K) j, conjugateGerm σ (τ (a j)) = τ (a j))
    (hW : ∀ i, W.row i ∈ relations a (biSpan K y z l p))
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z l p))
    (hw : Represents τ W w) (he : (pivotMinor W e).det ≠ 0) :
    ∀ᶠ n in atTop, ∀ j r, kernelChart (w n) e j r ∈ Set.range (algebraMap ℚ K) := by
  simp_rw [IsGalois.mem_range_algebraMap_iff_fixed, eventually_all]
  intro j r σ
  obtain ⟨V,hV,hv⟩ := conjugate_rows hy hz ha hW hw σ.symm
  have hker : V *ᵥ (kernelChart W e).col r = 0 := by
    have hc := (commonKernel_matrix W).mpr (kernelChart_eq W e he r)
    rw [hspan] at hc
    exact funext fun i ↦ hc _ (subset_span (hV i))
  have hm := hv.mulVec_zero (u := fun n ↦ (kernelChart (w n) e).col r)
    (fun j ↦ hw.chart e he j r) hker
  filter_upwards [hm, eventual_ne τ (hw.minor _) he] with n hn hd
  let x := (kernelChart (w n) e).col r
  have hσ : (w n) *ᵥ (σ ∘ x) = 0 := by
    ext i
    have h := congrArg σ (congrFun hn i)
    simpa [mulVec_apply_eq_sum, x, map_sum] using h
  have hfree : (σ ∘ x) ∘ freeRows e = x ∘ freeRows e := by
    ext i
    simp [x, Matrix.col, kernelChart_free, one_apply, apply_ite σ]
  exact congrFun (kernelChart_unique (w n) e hd hσ (kernelChart_eq _ e hd r) hfree) j

end OrbitProof
