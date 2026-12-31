module

public import OrbitProof.Simultaneous.Box

/-! The simultaneous exponent statement, with the prime set quantified last. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Filter
open scoped Topology

variable {m n k₀ : ℕ}

def Witness (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ)
    (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (q : ℕ → Fin m → ℤ) (h : ℕ → Fin k₀ → ℤ) (p : ℕ → Fin n → ℤ) : Prop :=
  Tendsto (fun r => vecHeight (q r)) atTop atTop ∧
  (∀ r, 1 < vecHeight (q r)) ∧
  (∀ r j, |(h r j : ℝ)| ≤ vecHeight (q r) ^ α j) ∧
  (∀ r i, 0 < |residual A (Sum.elim (q r) (h r)) (p r) i|) ∧
  (∀ i, Tendsto (fun r => log |residual A (Sum.elim (q r) (h r)) (p r) i| /
    log (vecHeight (q r))) atTop (𝓝 (-v i))) ∧
  ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
    (∀ j, Tendsto (fun r => log (out S (q r j)) / log (vecHeight (q r))) atTop (𝓝 1)) ∧
    (∀ j, Tendsto (fun r => log (out S (h r j)) / log (vecHeight (q r))) atTop (𝓝 (α j))) ∧
    (∀ i, Tendsto (fun r => log (out S (p r i)) / log (vecHeight (q r))) atTop (𝓝 1))

def Optimal (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (α : Fin k₀ → ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ q h p, Witness A α v q h p

end OrbitProof.Simultaneous
