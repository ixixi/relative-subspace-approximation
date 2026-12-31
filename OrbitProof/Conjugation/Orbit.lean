module

public import OrbitProof.Algebra.Composite
public import OrbitProof.Orbit.Conjugates

/-! Conjugation of the approximating data, the perturbation field and its algebraic closure. -/

@[expose] public noncomputable section

namespace OrbitProof

open NumberField Filter MvPolynomial
open scoped ComplexConjugate

/-- The enlarged first block still precedes both accuracy parameters. -/
theorem Admissible.conj {ι : Type} {u : ι → ℂ} (hu : Admissible u) :
    Admissible (fun i => conj (u i)) := by
  obtain ⟨K, hn, hg, m, hm, Y, hY, D, C, hC, ha⟩ := hu
  let G := K ≃ₐ[ℚ] K
  refine ⟨K, hn, hg, m, hm, G × Y, inferInstance, D, C, hC, ?_⟩
  intro σ hs hs' A hA
  obtain ⟨Z, T, hZ, hT, U, P, t, y, z, hb, hz, he⟩ := ha σ hs hs' A hA
  let v : K →+* ℂ := (starRingEnd ℂ).comp K.val.toRingHom
  obtain ⟨ρ, hr⟩ := recover_eval (Y := Y) (Z := Z) v
  let Q : T → Formula K (G × Y) (G × Z) ι := fun j =>
    ⟨conjugatePoly ρ (P j).den, fun i => conjugatePoly ρ ((P j).num i)⟩
  refine ⟨G × Z, T, inferInstance, hT, U, Q, t, fun n => allConjugates (y n),
    fun n => allConjugates (z n),
    fun j => ⟨(hb j).1.conjugate ρ, fun i => ((hb j).2 i).conjugate ρ⟩,
    allConjugates_aux z hz, ?_⟩
  filter_upwards [he] with n h
  have hc (p : MvPolynomial (Y ⊕ Z) K) :
      (eval (Sum.elim (allConjugates (y n)) (allConjugates (z n))) (conjugatePoly ρ p) : ℂ) =
        conj (eval (Sum.elim (y n) (z n)) p : ℂ) := by
    have h' := hr p (y n) (z n)
    change conj (_ : ℂ) = _ at h'
    rw [← h', Complex.conj_conj]
    rfl
  refine ⟨allConjugates_height _ _ h.1, ?_, fun i => ?_⟩
  · change eval _ (conjugatePoly ρ (P (t n)).den) ≠ 0
    rw [eval_conjugatePoly]
    exact (map_ne_zero_iff ρ ρ.injective).mpr h.2.1
  · unfold Q
    dsimp
    rw [hc, hc, ← map_div₀, ← map_sub, Complex.norm_conj]
    exact h.2.2 i

theorem IsOrbit.conj {x : ℂ} (hx : IsOrbit x) : IsOrbit (conj x) :=
  Admissible.conj hx

theorem conj_mem_orbitField {x : ℂ} (hx : x ∈ orbitField) : conj x ∈ orbitField :=
  IsOrbit.conj hx

theorem conj_mem_orbitClosure {x : ℂ} (hx : x ∈ orbitClosure) : conj x ∈ orbitClosure := by
  let c : orbitField →+* orbitField :=
    ((starRingEnd ℂ).comp orbitField.val.toRingHom).codRestrict orbitField
      (fun t => conj_mem_orbitField t.property)
  exact mem_algebraicClosure_iff'.mpr
    ((mem_algebraicClosure_iff'.mp hx).map_of_comp_eq c (starRingEnd ℂ) rfl)

end OrbitProof
