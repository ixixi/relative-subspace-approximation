module

public import OrbitProof.Orbit.Basic

/-! Passing auxiliary bounds to a subsequence of the given scales. -/

public section

namespace OrbitProof

open Filter

theorem IsAux.subseq {m : ℕ} {N : ℕ → ℝ} {z : ℕ → ℂ} (h : IsAux m N z)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IsAux m (N ∘ φ) (z ∘ φ) := by
  rcases h with ⟨C, hc⟩ | h
  · exact Or.inl ⟨C, hφ.eventually hc⟩
  · exact Or.inr (fun ε he => hφ.eventually (h ε he))

end OrbitProof
