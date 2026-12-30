module

public import OrbitProof.Estimates.Rate
public import OrbitProof.Orbit.Basic
public import OrbitProof.Orbit.Subsequence

/-! # A single approximation formula along a sequence of integer vectors -/

public section
namespace OrbitProof

open Filter NumberField
open scoped Topology Classical

variable {D I F Y A : Type} [Fintype D] [Field F]
    {e : F →+* ℂ} {S : Finset ℕ} {x : ℕ → D → ℤ} {x₀ : D → ℝ}
    {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ}

theorem WeightData.nonzero_all (h : WeightData e S x x₀ L w t β) (n : ℕ) : x n ≠ 0 := by
  intro he
  apply h.nonzero
  funext j
  have hz := (h.pattern j).resolve_right fun h => h n (congrFun he j)
  apply tendsto_nhds_unique (h.limit j)
  simp [hz]

theorem WeightData.limit_complex (h : WeightData e S x x₀ L w t β)
    (K : IntermediateField ℚ ℂ) (j : D) :
    Tendsto (fun n => K.val.toRingHom (x n j : K) / (vecHeight (x n) : ℂ)) atTop
      (𝓝 (x₀ j : ℂ)) := by
  simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_intCast, map_intCast] using
    (Complex.continuous_ofReal.tendsto _).comp (h.limit j)

omit [Fintype D] in
theorem LimitPlane.restore {R : Type} [Fintype R] {C : Matrix D R ℝ} {φ : ℕ → ℕ}
    (h : LimitPlane (x ∘ φ) x₀ C) : LimitPlane x x₀ C :=
  ⟨h.independent, h.contains, fun j hj => h.vanish j (fun n => hj (φ n))⟩

theorem Approximates.fixed {K : IntermediateField ℚ ℂ} {m d : ℕ} {C σ T : ℝ}
    {u : A → ℂ} (h : Approximates K m Y d C σ T u)
    (ht : Tendsto (scaleNat ∘ x) atTop atTop) :
    ∃ (Z : Type) (_ : Fintype Z) (t : ℕ) (P : Formula K Y Z A) (φ : ℕ → ℕ)
      (y : ℕ → Y → K) (z : ℕ → Z → K), StrictMono φ ∧ P.Bounded d t ∧
      (∀ j, IsAux m (fun n => scaleNat (x (φ n))) (fun n => (z n j : ℂ))) ∧
      (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ C*σ*scaleNat (x (φ n))) ∧
      ∀ᶠ n in atTop, P.Approx (y n) (z n) u (Real.exp (-T*scaleNat (x (φ n)))) := by
  obtain ⟨Z,U,_,_,t,P,f,y,z,hb,hz,ha⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, ∃ᶠ n in atTop, f (scaleNat (x n)) = j :=
    frequently_exists.mp (Eventually.of_forall (fun n => ⟨_, rfl⟩)).frequently
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hj
  let ψ := scaleNat ∘ x ∘ φ
  have hψ : Tendsto ψ atTop atTop := ht.comp hφ.tendsto_atTop
  exact ⟨Z,Fintype.ofFinite _,t,P j,φ,y ∘ ψ,z ∘ ψ,hφ,hb j,fun j => (hz j).subseq hψ,
    (hψ.eventually ha).mono (fun _ hn => hn.1),
    (hψ.eventually ha).mono (fun n hn => by rw [← hf n]; exact hn.2)⟩

end OrbitProof
