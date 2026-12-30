module

public import OrbitProof.Matrix.Extract

/-! Encoding the denominator, retained numerators, parameters and shift. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Filter Finset Real Matrix

variable {D : Type} [Fintype D]

theorem height_eq {a : D → ℤ} (h : 0 < vecHeight a) : ∃ j, |(a j : ℝ)| = vecHeight a := by
  have hs : (univ : Finset D).Nonempty := by
    by_contra! hn
    simp [vecHeight, hn] at h
  obtain ⟨j,-,hj⟩ := exists_mem_eq_sup _ hs (fun j ↦ (a j).natAbs)
  exact ⟨j, by rw [vecHeight, hj, ← norm_int_natAbs, Int.norm_eq_abs]⟩

theorem height_le {a : D → ℤ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ j, |(a j : ℝ)| ≤ x) :
    vecHeight a ≤ x := by
  by_cases ha : 0 < vecHeight a
  · obtain ⟨j,hj⟩ := height_eq ha
    exact hj ▸ h j
  exact (le_of_not_gt ha).trans hx

end OrbitProof.Products
