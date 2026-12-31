module

public import OrbitProof.Simultaneous.Spec
public import OrbitProof.Estimates.Outside

/-! The same sequence proves sharpness for every coordinate separately. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Filter Finset
open scoped Topology

variable {m n k₀ : ℕ}

/-- The three blocks record the integer factors in the original product. -/
def coordinate (S : Finset ℕ) (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ) :
    Fin m ⊕ Fin k₀ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => out S (q j)) (Sum.elim (fun j => out S (h j)) (fun i => out S (p i)))

def coordinateWeight (α : Fin k₀ → ℝ) : Fin m ⊕ Fin k₀ ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 1) (Sum.elim α (fun _ => 1))

theorem coordinate_pos (S : Finset ℕ) (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) : 0 < coordinate S q h p j := by
  rcases j with j | j | i <;> exact zero_lt_one.trans_le (out_ge_one _ _)

theorem coordinateWeight_pos {α : Fin k₀ → ℝ} (hα : ∀ j, 0 < α j)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) : 0 < coordinateWeight α j := by
  rcases j with j | j | i
  · exact zero_lt_one
  · exact hα j
  · exact zero_lt_one

/-- The residual of the concatenated input is the error in the two-block
bound with zero shift. -/
theorem residual_blocks (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ)
    (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ) (i : Fin n) :
    residual A (Sum.elim q h) p i =
      (∑ j, A i (.inl j) * (q j : ℝ)) + (∑ j, A i (.inr j) * (h j : ℝ)) - p i := by
  simp only [residual, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

def fullProduct (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (S : Finset ℕ)
    (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ) : ℝ :=
  (∏ j, out S (q j)) * (∏ j, out S (h j)) * (∏ i, out S (p i)) *
    ∏ i, |residual A (Sum.elim q h) p i|

/-- Exactly one integer factor is raised to the power `c`. -/
def changedProduct (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (S : Finset ℕ)
    (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) (c : ℝ) : ℝ :=
  coordinate S q h p j ^ c * (∏ a ∈ univ.erase j, coordinate S q h p a) *
    ∏ i, |residual A (Sum.elim q h) p i|

theorem fullProduct_eq (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (S : Finset ℕ)
    (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ) :
    fullProduct A S q h p = (∏ j, coordinate S q h p j) *
      ∏ i, |residual A (Sum.elim q h) p i| := by
  simp [fullProduct, coordinate, Fintype.prod_sum_type, mul_assoc]

theorem changedProduct_eq (A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ) (S : Finset ℕ)
    (q : Fin m → ℤ) (h : Fin k₀ → ℤ) (p : Fin n → ℤ)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) (c : ℝ) :
    changedProduct A S q h p j c = coordinate S q h p j ^ (c - 1) * fullProduct A S q h p := by
  rw [fullProduct_eq, ← mul_prod_erase univ (coordinate S q h p) (mem_univ j)]
  have he : coordinate S q h p j ^ c = coordinate S q h p j ^ (c - 1) * coordinate S q h p j := by
    rw [← Real.rpow_add_one (coordinate_pos S q h p j).ne', sub_add_cancel]
  simp only [changedProduct, he, mul_assoc]

variable {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ} {α : Fin k₀ → ℝ} {v : Fin n → ℝ}
    {q : ℕ → Fin m → ℤ} {h : ℕ → Fin k₀ → ℤ} {p : ℕ → Fin n → ℤ}
    {S : Finset ℕ}

theorem Witness.fullProduct_pos (w : Witness A α v q h p) (S : Finset ℕ) (r : ℕ) :
    0 < fullProduct A S (q r) (h r) (p r) := by
  rw [fullProduct_eq]
  exact mul_pos (prod_pos fun j _ => coordinate_pos _ _ _ _ j)
    (prod_pos fun i _ => w.2.2.2.1 r i)

theorem Witness.coordinate_limit (w : Witness A α v q h p) (hS : ∀ l ∈ S, Nat.Prime l)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) :
    Tendsto (fun r => log (coordinate S (q r) (h r) (p r) j) / log (vecHeight (q r)))
      atTop (𝓝 (coordinateWeight α j)) := by
  obtain ⟨hq, hh, hp⟩ := w.2.2.2.2.2 S hS
  rcases j with j | j | i
  · exact hq j
  · exact hh j
  · exact hp i

theorem Witness.product_limit (w : Witness A α v q h p)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) (hS : ∀ l ∈ S, Nat.Prime l) :
    Tendsto (fun r => log (fullProduct A S (q r) (h r) (p r)) / log (vecHeight (q r)))
      atTop (𝓝 (n : ℝ)) := by
  have ht := (tendsto_finsetSum univ (fun j _ => w.coordinate_limit hS j)).add
    (tendsto_finsetSum univ (fun i _ => w.2.2.2.2.1 i))
  have he : (∑ j : Fin m ⊕ Fin k₀ ⊕ Fin n, coordinateWeight α j) +
      (∑ i, -v i) = (n : ℝ) := by
    simp [coordinateWeight, Fintype.sum_sum_type, hs]
    ring
  rw [he] at ht
  apply ht.congr'
  filter_upwards with r
  rw [fullProduct_eq, log_mul (prod_pos fun j _ => coordinate_pos _ _ _ _ j).ne'
    (prod_pos fun i _ => w.2.2.2.1 r i).ne',
    log_prod (fun j _ => (coordinate_pos _ _ _ _ j).ne'),
    log_prod (fun i _ => (w.2.2.2.1 r i).ne'), add_div, sum_div, sum_div]

theorem Witness.changed_limit (w : Witness A α v q h p)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) (hS : ∀ l ∈ S, Nat.Prime l)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) (c : ℝ) :
    Tendsto (fun r => log (changedProduct A S (q r) (h r) (p r) j c) / log (vecHeight (q r)))
      atTop (𝓝 ((n : ℝ) - (1 - c) * coordinateWeight α j)) := by
  have ht := ((w.coordinate_limit hS j).const_mul (c - 1)).add (w.product_limit hs hS)
  rw [show (n : ℝ) - (1 - c) * coordinateWeight α j =
    (c - 1) * coordinateWeight α j + n by ring]
  apply ht.congr'
  filter_upwards with r
  have hp := coordinate_pos S (q r) (h r) (p r) j
  rw [changedProduct_eq, log_mul (Real.rpow_pos_of_pos hp _).ne' (w.fullProduct_pos S r).ne',
    log_rpow hp, add_div, mul_div_assoc]

theorem eventually_below_power {f H : ℕ → ℝ} {a b : ℝ}
    (hH : ∀ r, 1 < H r) (hf : ∀ r, 0 < f r)
    (ht : Tendsto (fun r => log (f r) / log (H r)) atTop (𝓝 a)) (hab : a < b) :
    ∀ᶠ r in atTop, f r < H r ^ b := by
  filter_upwards [ht.eventually (gt_mem_nhds hab)] with r hr
  have hp := zero_lt_one.trans (hH r)
  rw [← log_lt_log_iff (hf r) (Real.rpow_pos_of_pos hp _), log_rpow hp]
  exact (div_lt_iff₀ (log_pos (hH r))).mp hr

theorem Witness.exponent_failure (w : Witness A α v q h p)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) (hS : ∀ l ∈ S, Nat.Prime l)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, fullProduct A S (q r) (h r) (p r) < vecHeight (q r) ^ ((n : ℝ) + η) :=
  eventually_below_power w.2.1 (w.fullProduct_pos S) (w.product_limit hs hS)
    (lt_add_of_pos_right _ hη)

theorem Witness.factor_failure (w : Witness A α v q h p)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) (hS : ∀ l ∈ S, Nat.Prime l)
    (j : Fin m ⊕ Fin k₀ ⊕ Fin n) {c ε : ℝ}
    (he : ε < (1 - c) * coordinateWeight α j) :
    ∀ᶠ r in atTop, changedProduct A S (q r) (h r) (p r) j c <
      vecHeight (q r) ^ ((n : ℝ) - ε) := by
  refine eventually_below_power w.2.1 ?_ (w.changed_limit hs hS j c) (sub_lt_sub_left he _)
  intro r
  rw [changedProduct_eq]
  exact mul_pos (Real.rpow_pos_of_pos (coordinate_pos _ _ _ _ _) _) (w.fullProduct_pos S r)

/-- Choose the witnesses once, before choosing primes, an integer factor,
the reduced power or the margin in the claimed lower bound. -/
theorem Optimal.sharp (ho : Optimal A α v) (hα : ∀ j, 0 < α j)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    ∃ q h p, Witness A α v q h p ∧
      ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l) →
        (Tendsto (fun r => log (fullProduct A S (q r) (h r) (p r)) / log (vecHeight (q r)))
          atTop (𝓝 (n : ℝ))) ∧
        (∀ η : ℝ, 0 < η → ∀ᶠ r in atTop,
          fullProduct A S (q r) (h r) (p r) < vecHeight (q r) ^ ((n : ℝ) + η)) ∧
        ∀ (j : Fin m ⊕ Fin k₀ ⊕ Fin n) (c : ℝ), c < 1 →
          0 < (1 - c) * coordinateWeight α j ∧
          (Tendsto (fun r => log (changedProduct A S (q r) (h r) (p r) j c) /
            log (vecHeight (q r))) atTop (𝓝 ((n : ℝ) - (1 - c) * coordinateWeight α j))) ∧
          ∀ ε : ℝ, 0 < ε → ε < (1 - c) * coordinateWeight α j →
            ∀ᶠ r in atTop, changedProduct A S (q r) (h r) (p r) j c <
              vecHeight (q r) ^ ((n : ℝ) - ε) := by
  obtain ⟨q, h, p, w⟩ := ho
  exact ⟨q, h, p, w, fun _ hS =>
    ⟨w.product_limit hs hS, fun _ hη => w.exponent_failure hs hS hη, fun j c hc =>
      ⟨mul_pos (sub_pos.mpr hc) (coordinateWeight_pos hα j), w.changed_limit hs hS j c,
        fun _ _ he => w.factor_failure hs hS j he⟩⟩⟩

end OrbitProof.Simultaneous
