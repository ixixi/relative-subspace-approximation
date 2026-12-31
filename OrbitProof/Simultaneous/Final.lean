module

public import OrbitProof.Simultaneous.Limits
public import OrbitProof.RealPlanes.Formal

/-! Simultaneous sharpness for arbitrary input and output dimensions. -/

public section

namespace OrbitProof

open Real Filter
open scoped Topology

variable {m n k₀ : ℕ}

namespace Simultaneous

/-- The sequence depends on the weights and the matrix, but is selected
before the finite set of primes. -/
theorem optimal {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ} (h : Lower A)
    (hm : 0 < m) (hn : 0 < n) (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    Optimal A α v := by
  obtain ⟨t, u, p, hd⟩ := diagonal h hm hn hα hv hs
  let q := fun r j => u r (.inl j)
  let b := fun r j => u r (.inr j)
  let H := fun r => vecHeight (q r)
  have hsplit (r) : Sum.elim (q r) (b r) = u r := by
    funext j
    cases j <;> rfl
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun r => le_trans (show (r : ℝ) ≤ r + 2 by simp) (hd r).1) tendsto_natCast_atTop_atTop
  have ht' (r) : 0 < t r := lt_of_lt_of_le (by positivity) (hd r).1
  obtain ⟨hH, hlim, hratio⟩ := height_limit (H := H) ht ht'
    (fun r => (hd r).2.2.1) (fun r => (hd r).2.2.2.1)
  have hf := factor_limits h hm hn hα hv hs ht ht' (fun r => (hd r).2.1) hratio
  refine ⟨q, b, p, hlim, hH, fun r => (hd r).2.2.2.2.1, ?_, ?_, ?_⟩
  · intro r i
    rw [hsplit]
    exact errors_positive h (hd r).2.1.1 (p r) i
  · intro i
    simp only [hsplit]
    exact hf ∅ (by simp) (.inr (.inr i))
  · intro S hS
    refine ⟨fun j => hf S hS (.inl (.inl j)), fun j => hf S hS (.inl (.inr j)), ?_⟩
    intro i
    have hp : Tendsto (fun r => log (out S (p r i) / vecHeight (u r)) / log (H r))
        atTop (𝓝 0) := hf S hS (.inr (.inl i))
    have hc := hp.add_const 1
    rw [zero_add] at hc
    refine hc.congr fun r => ?_
    have he : vecHeight (u r) = H r := (hd r).2.2.2.2.2
    have hpos := zero_lt_one.trans (hH r)
    rw [he, log_div (zero_lt_one.trans_le (out_ge_one _ _)).ne' hpos.ne',
      sub_div, div_self (log_pos (hH r)).ne', sub_add_cancel]

/-- At the endpoint of the parameter range the auxiliary factors equal one. -/
theorem unit_aux {H : ℝ} {z : ℤ} (S : Finset ℕ)
    (hz : |(z : ℝ)| ≤ H ^ (1 - (1 : ℝ))) : out S z = 1 :=
  le_antisymm (out_cap S le_rfl (by simpa using hz)) (out_ge_one _ _)

end Simultaneous

variable {Ω : IntermediateField k ℂ} {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) (composite Ω)}

theorem R0.simultaneousOptimal (hΩ : ST Ω) (hr : R0 A)
    (hx : ∀ i j, (A i j : ℂ).im = 0)
    (hm : 0 < m) (hn : 0 < n) (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    Simultaneous.Optimal (A.map fun x => (x : ℂ).re) α v :=
  Simultaneous.optimal (Simultaneous.of_shift (hr.shift hΩ hx)) hm hn α v hα hv hs

theorem FR.simultaneousOptimal (hΩ : ST Ω) (hr : FR (separation hΩ) A)
    (hx : ∀ i j, (A i j : ℂ).im = 0)
    (hm : 0 < m) (hn : 0 < n) (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    Simultaneous.Optimal (A.map fun x => (x : ℂ).re) α v :=
  Simultaneous.optimal (Simultaneous.of_shift (shift (hr.parameters hΩ hx))) hm hn α v hα hv hs

end OrbitProof
