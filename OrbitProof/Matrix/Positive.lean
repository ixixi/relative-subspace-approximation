module

public import OrbitProof.Matrix.Restricted

/-! The strict weight excess contradicts the two simultaneous weighted conclusions. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Matrix Finset Filter Real

variable {I J H F T : Type} [Fintype I] [Fintype J] [Fintype H] [DecidableEq I]
    [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {e : F →+* ℂ}

theorem no_excess {X : Matrix I J F} (Y : Matrix I H F) (b : I → F)
    (hr : FormalRank χ ρ X) (hw : WeightBound e χ ρ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {τ δ r : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr' : 0 < r) (hr'' : r ≤ 1)
    (a : ℕ → (J ⊕ I) ⊕ Option H → ℤ)
    (hA : Tendsto (fun n ↦ vecHeight (a n)) atTop atTop)
    (hh : ∀ n j, ‖a n (.inr j)‖ ≤ vecHeight (a n) ^ (1-τ))
    (he : ∀ n i, err e (augmented X Y b) (a n) i ≤ vecHeight (a n) ^ (1-r))
    (hv : ∀ n, (∏ j, out S (a n j)) * (∏ i, err e (augmented X Y b) (a n) i) <
      vecHeight (a n) ^ ((Fintype.card I : ℝ) - δ)) : False := by
  classical
  have hm : ∀ᶠ n in atTop, ∃ j ∈ univ, 1 ≤ |(a n j : ℝ) / vecHeight (a n)| := by
    filter_upwards [hA.eventually (eventually_gt_atTop 0)] with n hn
    obtain ⟨j,hj⟩ := height_eq hn
    exact ⟨j,mem_univ _, by rw [abs_div,hj,abs_of_pos hn,div_self hn.ne']⟩
  obtain ⟨φ,a₀,w,t,β,-,ha,-,hpos,hx⟩ := extract hS univ hδ hδ' le_rfl hr'.le
    hr'' zero_lt_one hA hm (.of_forall he) (.of_forall (by simpa using hv))
  obtain ⟨R,fr,dr,nr,C,hc,hineq,hloss⟩ := hw ha
  have ht j : t (.inr j) < 1 :=
    (small ha _ hτ' (.of_forall fun n ↦ hh (φ n) j)).trans_lt (by linarith)
  have h := addWeights hineq hloss hc.independent
    (fun j ↦ ⟨(ha.bounds j).1,(ha.bounds j).2.2⟩) univ
    (fun i _ ↦ hr'.trans_le (hpos i)) (fun u N hn _ hz ↦ by
      simpa only [Fintype.card_fin] using
        (augmented_rank Y b hr hc.independent hn (fun j ↦ hz _ (ht j))))
  simp only [sub_zero] at hx
  exact hx.not_ge h.2

end OrbitProof.Products
