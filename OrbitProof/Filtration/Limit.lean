module

public import OrbitProof.Filtration.Conjugate

/-! Limits of normalized charts. Rational entries give the same real
matrix at every embedding. The points themselves need not be in the limit plane. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Matrix Module Submodule
open scoped Topology

variable {D R I J K M : Type} [Field K] [Field M] [Algebra K M]
  [Fintype D] [Fintype R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq R]

/-- A fixed linear relation on germs holds on a common tail of representatives. -/
theorem same_tail {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M} {w : ℕ → Matrix I D K}
    {V : Matrix J D M} {v : ℕ → Matrix J D K}
    {e : R ⊕ I ≃ D} (he : (pivotMinor W e).det ≠ 0)
    (hw : Represents τ W w) (hv : Represents τ V v)
    (hs : span M (Set.range V.row) ≤ span M (Set.range W.row)) :
    ∀ᶠ n in atTop, ∀ x, w n *ᵥ x = 0 → v n *ᵥ x = 0 := by
  have h (r : R) : V *ᵥ (kernelChart W e).col r = 0 := by
    have hc := (commonKernel_matrix W).mpr (kernelChart_eq W e he r)
    exact funext fun j ↦ hc _ (hs (subset_span (Set.mem_range_self j)))
  have hh := eventually_all.mpr fun r ↦ hv.mulVec_zero
    (u := fun n ↦ (kernelChart (w n) e).col r) (fun j ↦ hw.chart e he j r) (h r)
  filter_upwards [hh, eventual_ne τ (hw.minor (depRows e)) he] with n hn hdet x hx
  have hmul : v n * kernelChart (w n) e = 0 :=
    Matrix.ext fun i j ↦ congrFun (hn j) i
  rw [← kernelChart_reconstruct (w n) e hdet hx, mulVec_mulVec, hmul, zero_mulVec]

/-- Restriction to a further subsequence is defined on the ring of germs. -/
def restrictGerm {φ : ℕ → ℕ} (hφ : StrictMono φ) : SeqGerm K →ₐ[K] SeqGerm K where
  toFun z := z.compTendsto φ hφ.tendsto_atTop
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    obtain ⟨u,rfl⟩ := germ_rep x
    obtain ⟨v,rfl⟩ := germ_rep y
    rfl
  map_mul' x y := by
    obtain ⟨u,rfl⟩ := germ_rep x
    obtain ⟨v,rfl⟩ := germ_rep y
    rfl
  commutes' c := rfl

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem Represents.subseq {τ : M →ₐ[K] SeqGerm K} {W : Matrix I D M}
    {w : ℕ → Matrix I D K} (hw : Represents τ W w)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Represents ((restrictGerm hφ).comp τ) W (w ∘ φ) := by
  intro i j
  rw [AlgHom.comp_apply, hw i j]; rfl

omit [Fintype D] in
theorem minor_of_limit {τ : M →ₐ[K] SeqGerm K} {C : Matrix D R M}
    {c : ℕ → Matrix D R K} {L : Matrix D R ℝ}
    (hc : Represents τ C c) (ι : K →+* ℂ)
    (ht : ∀ i j, Tendsto (fun n ↦ ι (c n i j)) atTop (𝓝 (L i j : ℂ)))
    {B : R → D} (hB : (L.submatrix B id).det ≠ 0) :
    IsUnit (C.submatrix B id) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro he
  have he' := (show Represents τ Cᵀ (fun n ↦ (c n)ᵀ) from fun i j ↦ hc j i).minor B
  have ht' : (Cᵀ.submatrix id B).det = (C.submatrix B id).det := det_transpose _
  rw [ht', he, map_zero, ← map_zero (germMap K)] at he'
  have hzero : ∀ᶠ n in atTop, ((c n).submatrix B id).det = 0 := by
    filter_upwards [germMap_eq.mp he'.symm] with n hn
    exact (det_transpose ((c n).submatrix B id)).symm.trans hn
  let F (n : ℕ) := ((c n).submatrix B id).map ι
  let G := (L.submatrix B id).map Complex.ofReal
  have hdet : Tendsto (fun n ↦ (F n).det) atTop (𝓝 G.det) := by
    simp only [det_apply']
    apply tendsto_finsetSum
    intro σ _
    apply tendsto_const_nhds.mul
    apply tendsto_finsetProd
    exact fun i _ ↦ ht _ _
  have h0 : Tendsto (fun n ↦ (F n).det) atTop (𝓝 0) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hzero] with n hn
    exact (ι.map_det _).symm.trans (by rw [hn, map_zero])
  have hG : G.det ≠ 0 := by
    rw [show G.det = Complex.ofRealHom ((L.submatrix B id).det) from
      (Complex.ofRealHom.map_det _).symm]
    exact (map_ne_zero _).mpr hB
  exact hG (tendsto_nhds_unique hdet h0)

omit [Fintype D] [Fintype I] [DecidableEq I] in
theorem limit_columns {e : R ⊕ I ≃ D} {L : Matrix D R ℝ}
    (h : L.submatrix (freeRows e) id = 1) :
    LinearIndependent ℝ L.col := by
  rw [← mulVec_injective_iff]
  intro x y he
  have h' : L.submatrix (freeRows e) id *ᵥ x = L.submatrix (freeRows e) id *ᵥ y :=
    congrArg (fun z ↦ z ∘ freeRows e) he
  simpa [h] using h'

omit [Fintype D] [DecidableEq I] [Fintype I] [DecidableEq R] in
theorem limit_reconstruct {e : R ⊕ I ≃ D} {L : Matrix D R ℝ}
    {c : ℕ → Matrix D R K} {a : ℕ → D → K} {b : D → ℝ} {H : ℕ → ℝ} (ι : K →+* ℂ)
    (ht : ∀ i j, Tendsto (fun n ↦ ι (c n i j)) atTop (𝓝 (L i j : ℂ)))
    (ha : ∀ j, Tendsto (fun n ↦ ι (a n j) / H n) atTop (𝓝 (b j : ℂ)))
    (he : ∀ᶠ n in atTop, c n *ᵥ (a n ∘ freeRows e) = a n) :
    L *ᵥ (b ∘ freeRows e) = b := by
  ext j
  have hx : Tendsto (fun n ↦ ∑ i, ι (c n j i) * (ι (a n (freeRows e i)) / H n))
      atTop (𝓝 ((∑ i, L j i * b (freeRows e i) : ℝ) : ℂ)) := by
    push_cast
    exact tendsto_finsetSum _ (fun i _ ↦ (ht j i).mul (ha (freeRows e i)))
  apply Complex.ofReal_injective
  refine tendsto_nhds_unique hx ((ha j).congr' ?_)
  filter_upwards [he] with n hn
  simp only [← mul_div_assoc, ← Finset.sum_div, ← map_mul, ← map_sum]
  exact congrArg (fun x ↦ ι x / H n) (congrFun hn j).symm

end OrbitProof
