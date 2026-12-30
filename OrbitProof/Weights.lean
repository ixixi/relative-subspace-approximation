module

public import Mathlib

/-!
Candidate elementary lemmas for the last rank and weight calculations.
These proofs have not been checked in the pinned toolchain.
-/

public section

namespace OrbitProof

theorem strictDimension (r u b : ℕ) (hu : u ≤ r)
    (h : r - u + min u b < r) : b < u := by
  by_contra hbu
  have hle : u ≤ b := Nat.le_of_not_gt hbu
  rw [min_eq_left hle, Nat.sub_add_cancel hu] at h
  exact (Nat.lt_irrefl r) h

theorem sumBudget {ι : Type} [DecidableEq ι]
    (B J : Finset ι) (t β : ι → ℝ) (w : ℝ)
    (hJB : J ⊆ B) (hfull : ∀ j ∈ B, j ∉ J → t j = 1)
    (hw : w + (∑ j ∈ J, (1 - t j)) +
      (∑ j ∈ B, (t j - β j)) ≤ (B.card : ℝ)) :
    w ≤ ∑ j ∈ B, β j := by
  have he : (∑ j ∈ J, (1 - t j)) = ∑ j ∈ B, (1 - t j) := by
    apply Finset.sum_subset hJB
    intro j hj hn
    rw [hfull j hj hn, sub_self]
  rw [he, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hw
  have hone : (∑ _j ∈ B, (1 : ℝ)) = (B.card : ℝ) := by simp
  linarith

end OrbitProof
