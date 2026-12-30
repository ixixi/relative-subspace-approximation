module

public import OrbitProof.Estimates.Arch

/-! # A joint estimate for all the marked places at one degree stage -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : IntermediateField ℚ ℂ} [NumberField F] {Ω : IntermediateField k ℂ}
    {Y Z J : Type} [Fintype Y] [Fintype Z] [Fintype J] [Nonempty J] [DecidableEq J]

/-- Each place may require a further subsequence. The common denominator
is fixed before the final subsequence and the projected input is shared. -/
theorem stageGain (hΩ : ST Ω) {S : Marks F} {m : ℕ}
    (hm : ∀ v ∉ S, v.abv (m : F) = 1)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {η : ℝ} (hη : 0 ≤ η)
    {y : ℕ → Y → F} {z : ℕ → Z → F}
    (hy : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n)
    (hz : ∀ j, IsAux m N (fun n => (z n j : ℂ)))
    {L P : ℕ} (ex : J → (Y → ℕ) × (Z → ℕ)) (hex : ∀ j, ex j ∈ exponentBox Y Z L P)
    (a : ℕ → J → F) (u : ℕ → J → F) (hu : ∀ n j, u n j = biMon (y n) (z n) (ex j))
    (hind : IndependentTail (fun n => a n * u n))
    {B : ℝ} (hB : 0 ≤ B)
    (hB' : ∀ᶠ n in atTop, ∀ j, height (a n j) ≤ B * N n)
    (haway : ∀ᶠ n in atTop, ∀ j, Away S (a n j))
    {b e : ℝ}
    (harch : ∀ (v : InfinitePlace F) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ A : Matrix J J Ω, A.det ≠ 0 ∧
        ArchAt v A (fun n => a n * u n) u N b (φ ∘ ψ))
    (hfin : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, finiteProduct S (a n) ≤ exp ((e + ε) * N n)) :
    0 ≤ b + e + Fintype.card J * (blockFactor F Y * L * η) := by
  obtain ⟨D, hD, hcost⟩ := columnCost hm hN hη hy hz L P
  obtain ⟨C, hC, hl⟩ := biMon_heightBound hN hη hy hz L P
  obtain ⟨φ, hφ, h⟩ := simultaneousSubsequence
    (fun v φ => ∃ A : Matrix J J Ω, A.det ≠ 0 ∧
      ArchAt v A (fun n => a n * u n) u N b φ)
    (by rintro v φ ψ ⟨A, hd, ha⟩ hψ; exact ⟨A, hd, ha.comp hψ⟩) harch
  choose A ha hv using h
  have ht := hφ.tendsto_atTop
  apply gain_nonneg hΩ S (fun v => (A v).map Ω.val)
    (fun v => mapped_rows (A v) (ha v)) (fun v i j => (A v i j).prop)
    (hN.comp ht) (a := a ∘ φ) (u := u ∘ φ) (hind.comp ht)
    hC hB _ (ht.eventually hB') (ht.eventually haway) (D := D ∘ φ)
    (fun n => hD (φ n)) _ (fun ε he => ht.eventually (hfin ε he))
  · intro ε he
    filter_upwards [ht.eventually (hcost ε he)] with n hn
    intro j
    simp only [Function.comp_apply, hu]
    exact hn.2 (ex j) (hex j)
  · filter_upwards [ht.eventually hl] with n hn
    intro j
    simp only [Function.comp_apply, hu]
    exact hn (ex j) (hex j)
  · exact fun ε he => eventually_all.mpr fun v => hv v ε he

end OrbitProof
