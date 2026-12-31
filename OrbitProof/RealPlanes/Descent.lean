module

public import OrbitProof.RealPlanes.Adjoin
public import OrbitProof.RealPlanes.Polynomial
public import OrbitProof.Conjugation.Roots

/-!
# Real specialization by converging algebraic sequences

For a finite set of real elements we work in a subfield containing them.
We adjoin one generator at a time. A transcendental generator can be
approximated by rationals. An algebraic generator is a simple root, so the
real roots of the approximating equations can be chosen convergently.
-/

public noncomputable section

namespace OrbitProof.RealDescent

open Filter Topology Polynomial

variable {K L : Subfield ℝ} {σ : L →+* SeqRing ℝ}

theorem lift_root (hσ : ∀ z : L, Tracks K z (σ z)) (x : ℝ) :
    ∃ u, Tracks K x u ∧ eval₂ σ u (minpoly L x) = 0 := by
  by_cases hx : IsIntegral L x
  · let p := minpoly L x
    let P := p.map (algebraMap L ℝ)
    have hP : P.eval x = 0 := by
      unfold P
      rw [eval_map]
      exact minpoly.aeval L x
    have hd : (derivative P).eval x ≠ 0 := by
      unfold P
      rw [derivative_map, eval_map]
      exact (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval L x)
    obtain ⟨q, ht, he⟩ := polynomials hσ p
    let Q := fun n => (q n).map (algebraMap (algebraicClosure K ℝ) ℝ)
    have hQ : ∀ t : ℝ, Tendsto (fun n => (Q n).eval t) atTop (𝓝 (P.eval t)) := by
      intro t
      simp only [P, Q, eval_map]
      exact ht t
    obtain ⟨y, hy, hz⟩ := simpleRootLimit hP hd Q hQ
    refine ⟨(↑y : SeqRing ℝ), tracks_of_eventually hy ?_, ?_⟩
    · filter_upwards [hz] with n hn using algebraic_root hn.1 hn.2
    · change eval₂ σ _ p = 0
      rw [← he y]
      apply Germ.coe_eq.mpr
      filter_upwards [hz] with n hn
      have he' := hn.2
      unfold Q at he'
      rw [eval_map] at he'
      exact he'
  · obtain ⟨u, hu⟩ := tracks_rat K x
    exact ⟨u, hu, by rw [minpoly.eq_zero hx, eval₂_zero]⟩

/-- All polynomial relations on finitely many real coordinates over a real
subfield can be preserved in germs of real algebraic approximations. -/
theorem finite_extension (K : Subfield ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∃ (L : Subfield ℝ) (σ : L →+* SeqRing ℝ), K ≤ L ∧ S ⊆ L ∧
      (∀ z : L, Tracks K z (σ z)) ∧
      ∀ z : L, (z : ℝ) ∈ K → σ z = constant ℝ z := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    exact ⟨K, (constant ℝ).comp K.subtype, le_rfl, Set.empty_subset _,
      tracks_const, fun _ _ => rfl⟩
  | @insert x S _ _ ih =>
    obtain ⟨L, σ, hK, hL, hσ, hc⟩ := ih
    obtain ⟨u, hu, h⟩ := lift_root hσ x
    obtain ⟨τ, hτ, he⟩ := extend hσ x u hu h
    let F := IntermediateField.adjoin L {x}
    have hLF : L ≤ F.toSubfield := fun z hz => F.algebraMap_mem ⟨z, hz⟩
    refine ⟨F.toSubfield, τ, hK.trans hLF, Set.insert_subset ?_ (hL.trans hLF), hτ,
      fun z hz => ?_⟩
    · exact IntermediateField.mem_adjoin_simple_self L x
    · exact (he ⟨z.val, hK hz⟩).trans (hc _ hz)

end OrbitProof.RealDescent
