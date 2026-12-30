module

public import OrbitProof.Orbit.Factorial
public import OrbitProof.Orbit.Factorial.Lines
public import OrbitProof.Matrix.ProductSpec

/-!
# Limitations of the fixed-space and nearest-integer conclusions
-/

public section

namespace OrbitProof

open Filter

/-- For an arbitrary finite collection of proper linear subspaces, there
are integer points beyond every height threshold with tiny nonzero product
that belong to none of those subspaces. -/
theorem factorialNoFixedLines (L : Finset (Submodule ℝ (Fin 2 → ℝ)))
    (hL : ∀ S ∈ L, S ≠ ⊤) (T : ℝ) :
    ∃ q p : ℤ, 0 < q ∧ 0 < p ∧ p ≤ q ∧ T ≤ (q : ℝ) ∧
      0 < (q : ℝ) * |(q : ℝ) * factorialSeries - p| ∧
      (q : ℝ) * |(q : ℝ) * factorialSeries - p| < (q : ℝ)⁻¹ ∧
      ∀ S ∈ L, ![(q : ℝ), (p : ℝ)] ∉ S := by
  obtain ⟨j, ⟨hj, ht⟩, hesc⟩ := (((eventually_ge_atTop (3 : ℕ)).and
    (factDen_atTop.eventually_ge_atTop T)).and (factPair_escape L hL)).exists
  have hp : 0 < factNum j := by
    have h := factSum_strictMono (by omega : 0 < j)
    rw [show factSum 0 = 0 by simp [factSum_eq], factSum] at h
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at h
    simp at h
  refine ⟨↑(factDen j), ↑(factNum j), by exact_mod_cast factDen_pos j, by exact_mod_cast hp,
    by exact_mod_cast factNum_le j, ?_⟩
  push_cast
  exact ⟨ht, (fact_product_bound j (by omega)).1, fact_product_small j hj, hesc⟩

/-- Merely requiring transcendence over the rationals cannot replace R0. -/
theorem factorialNearestFails :
    ¬ NearestBound orbitField.val.toRingHom
      (fun _ _ => (⟨(factorialSeries : ℂ), factorialOrbit⟩ : orbitField) :
        Matrix Unit Unit orbitField) := by
  intro h
  obtain ⟨T, _, hT⟩ := h ∅ (by simp) 1 one_pos
  obtain ⟨j, hj, ht⟩ := ((eventually_ge_atTop (3 : ℕ)).and
    (factDen_atTop.eventually_ge_atTop T)).exists
  let q : Unit → ℤ := fun _ => (factDen j : ℤ)
  have hq : vecHeight q = (factDen j : ℝ) := by simp [q, vecHeight]
  have hge := hT q (hq.symm ▸ ht)
  have hp := factDen_pos j
  have hn : 0 < (factDen j : ℝ) := by exact_mod_cast hp
  have hr : |(factDen j : ℝ) * factorialSeries - round ((factDen j : ℝ) * factorialSeries)| ≤
      |(factDen j : ℝ) * factorialSeries - factNum j| := by
    simpa only [Int.cast_natCast] using round_le ((factDen j : ℝ) * factorialSeries) (factNum j)
  apply (fact_product_small j hj).not_ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hn.le)
  rw [hq, Real.rpow_neg hn.le, Real.rpow_one] at hge
  simpa [out, q, hp.ne', mul_comm factorialSeries] using hge

end OrbitProof
