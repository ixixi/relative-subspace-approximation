module

public import OrbitProof.Pivot.DetPolynomial
public import OrbitProof.Pivot.Cofactor

/-!
# Excluding a full system of positive-weight rows

The degree budget for the scalar estimate is fixed before the moving chart,
the polynomial system and its second bidegree. The scalar comparison sequence
is constructed here, including the permutation sign and complementary minor.
-/

@[expose] public noncomputable section

open Matrix TensorProduct Filter Topology NumberField Asymptotics

namespace OrbitProof

variable {Ω : IntermediateField k ℂ} {I D J : Type}

private theorem applyAdd {R : Type} [CommRing R] (f : R →+* ℂ) (x y : R) :
    f (x + y) = f x + f y := map_add f x y

private theorem applyMul {R : Type} [CommRing R] (f : R →+* ℂ) (x y : R) :
    f (x * y) = f x * f y := map_mul f x y

private theorem applySum {R : Type} [CommRing R] [Fintype D] (f : R →+* ℂ) (x : D → R) :
    f (∑ i, x i) = ∑ i, f (x i) := map_sum f x _

theorem TensorTendsto.value {P : ℕ → Ω ⊗[k] ℂ} {L : Ω ⊗[k] ℂ}
    (h : TensorTendsto P L) :
    Tendsto (fun n => tensorValue Ω (P n)) atTop (𝓝 (tensorValue Ω L)) := by
  induction h with
  | tmul c h =>
    simp only [tensorValue_tmul]
    exact h.const_mul _
  | add _ _ ih jh => simp only [applyAdd]; exact ih.add jh
  | congr _ he ih => exact ih.congr' (he.mono fun _ h => congrArg _ h)

theorem tensorValue_normalized [Fintype D] (P : Matrix I D (Ω ⊗[k] ℂ)) (C : Matrix D I ℂ)
    (b : ℂ) (i j : I) :
    tensorValue Ω ((normalizeRight P b * rightMatrix k Ω C) i j) =
      (b⁻¹ • (P.map (tensorValue Ω)) * C) i j := by
  simp only [normalizeRight, rightMatrix, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, applyMul, applySum, tensorValue_tmul,
    OneMemClass.coe_one, one_mul]

theorem tensorValue_block [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ⊕ J ≃ D) (P : Matrix I D (Ω ⊗[k] ℂ)) (W : Matrix J D ℂ) :
    tensorValue Ω (blockStack e P (rightMatrix k Ω W)).det =
      (blockStack e (P.map (tensorValue Ω)) W).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  change (blockStack e P _).map (tensorValue Ω) = _
  ext (i | i) j
  · rfl
  · change tensorValue Ω ((1 : Ω) ⊗ₜ[k] W i (e j)) = W i (e j)
    rw [tensorValue_tmul, OneMemClass.coe_one, one_mul]

theorem TensorPolynomial.mono {K : IntermediateField ℚ ℂ} {Y Z : Type}
    {ξ : ℕ → Y ⊕ Z → K} {d u d' u' : ℕ} {P : ℕ → Ω ⊗[k] ℂ}
    (hp : TensorPolynomial ξ d u P) (hd : d ≤ d') (hu : u ≤ u') :
    TensorPolynomial ξ d' u' P := by
  obtain ⟨A, _, c, p, hdeg, hrep⟩ := hp
  exact ⟨A, inferInstance, c, p, fun a => (hdeg a).mono hd hu, hrep⟩

/-- This is the scalar-estimate specialization of the determinant argument.
The input vector v consists of the free coordinates divided by the height.
No variables for the integer point occur in the comparison polynomial. -/
theorem ScalarBound.exclude_block (hs : ScalarBound Ω)
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (Y : Type) [Finite Y] (dmax m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (Z I J D : Type) [Finite Z] [Fintype I] [Fintype J] [Fintype D]
      [DecidableEq I] [DecidableEq J] (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
      (d u l p : ℕ) (N r : ℕ → ℝ) (y : ℕ → Y → K) (z : ℕ → Z → K)
      (b : ℕ → ℂ) (P : ℕ → Matrix I D (Ω ⊗[k] ℂ)) (P₀ : Matrix I D (Ω ⊗[k] ℂ))
      (W : ℕ → Matrix J D ℂ) (C : ℕ → Matrix D I ℂ) (C₀ : Matrix D I ℂ)
      (v : ℕ → I → ℂ),
      Fintype.card I * d + Fintype.card J * l ≤ dmax →
      Tendsto N atTop atTop → r =o[atTop] N →
      (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n) →
      (∀ j, IsAux m N (fun n => (z n j : ℂ))) →
      (∀ i j, TensorPolynomial (fun n => Sum.elim (y n) (z n)) d u (fun n => P n i j)) →
      (∀ i j, TensorPolynomial (fun n => Sum.elim (y n) (z n)) l p
        (fun n => (1 : Ω) ⊗ₜ[k] W n i j)) →
      (∀ᶠ n in atTop, b n ≠ 0) →
      (∀ᶠ n in atTop, (C n).submatrix (e ∘ σ ∘ Sum.inl) id = 1) →
      (∀ᶠ n in atTop, W n * C n = 0) →
      (∀ᶠ n in atTop, ((W n).submatrix id (e ∘ σ ∘ Sum.inr)).det ≠ 0) →
      (∀ i j, Tendsto (fun n => C n i j) atTop (𝓝 (C₀ i j))) →
      (∀ i j, TensorTendsto (fun n => normalizeRight (P n) (b n) i j) (P₀ i j)) →
      (∀ᶠ n in atTop, ∀ i j, ‖C n i j‖ ≤ 1) →
      (∀ᶠ n in atTop, ‖C n *ᵥ v n‖ = 1) →
      (∀ᶠ n in atTop, ‖((b n)⁻¹ • (P n).map (tensorValue Ω)) *ᵥ (C n *ᵥ v n)‖ ≤
        Real.exp (-δ * N n + r n)) →
      (P₀ * rightMatrix k Ω C₀).det = 0 := by
  obtain ⟨η, hη, he⟩ := hs.tensor K Y dmax m hm (δ / 2) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro Z I J D _ _ _ _ _ _ e σ d u l p N r y z b P P₀ W C C₀ v
    hdeg hN hr hy hz hp hw hb hi hW hminor hc hlim hcb hv hres
  by_contra hdet
  let G := fun n => (blockStack e (P n) (rightMatrix k Ω (W n))).det
  let β := fun n => blockDen e σ (b n) (W n)
  have hprod := TensorTendsto.mul_rightMatrix
    (P := fun n => normalizeRight (P n) (b n)) hlim hc
  have hb' : ∀ᶠ n in atTop, β n ≠ 0 := by
    filter_upwards [hb, hminor] with n hn hw'
    exact blockDen_ne_zero e σ hn hw'
  refine he Z _ N y z β G _ ((TensorPolynomial.stacked e (W := W) (M := P) hp hw).mono
    hdeg le_rfl) hN hy hz hb' hdet ?_ ?_
  · refine (TensorTendsto.det (P := fun n => normalizeRight (P n) (b n) *
      rightMatrix k Ω (C n)) hprod).congr ?_
    filter_upwards [hb, hi, hW, hminor] with n hbn hin hWn hmn
    exact (blockDet_formal e σ (P n) (W n) (C n) hin hWn hbn hmn).symm
  · let M := fun n => (b n)⁻¹ • (P n).map (tensorValue Ω) * C n
    let L := (P₀ * rightMatrix k Ω C₀).map (tensorValue Ω)
    have hm' : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j)) := by
      intro i j
      simpa only [M, L, Matrix.map_apply, tensorValue_normalized] using (hprod i j).value
    have hv' : ∀ᶠ n in atTop, 1 ≤ Fintype.card I * ‖v n‖ := by
      filter_upwards [hcb, hv] with n hn hvn
      exact chart_norm_lower _ _ hn hvn
    have hbound := cofactor_exp_bound hδ hN hr hm' hv' (by
      simpa only [M, mulVec_mulVec] using hres)
    filter_upwards [hb, hi, hW, hminor, hbound] with n hbn hin hWn hmn hdn
    unfold G β
    rw [tensorValue_block, blockDet_numeric e σ _ _ _ hin hWn hbn hmn]
    exact hdn

end OrbitProof
