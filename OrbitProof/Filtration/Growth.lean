module

public import OrbitProof.Filtration.Bidegree

/-! Uniform degree choices. The first list of stages depends only on
the first variable count and increment, the ambient dimension and the slack. -/

@[expose] public noncomputable section

namespace OrbitProof

open Module Submodule Filter
open scoped Topology

def growthFactor (s n b : ℕ) : ℝ :=
  ((n+b+s).choose s : ℝ) / ((n+s).choose s : ℝ)

theorem growthFactor_pos (s n b : ℕ) : 0 < growthFactor s n b :=
  div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_left s (n+b)))
    (by exact_mod_cast Nat.choose_pos (Nat.le_add_left s n))

@[simp] theorem growthFactor_zero (s n : ℕ) : growthFactor s n 0 = 1 := by
  unfold growthFactor
  exact div_self (by exact_mod_cast (Nat.choose_pos (Nat.le_add_left s n)).ne')

theorem growthFactor_succ (s n b : ℕ) :
    growthFactor s n (b+1) =
      growthFactor s n b * (((b+s+1 : ℕ) : ℝ) + n) / (((b+1 : ℕ) : ℝ) + n) := by
  have h := Nat.choose_mul_succ_eq (n+b+s) s
  rw [show n+b+s+1-s = n+b+1 by omega, show n+b+s+1 = n+(b+1)+s by omega] at h
  have he : (((n+b+s).choose s : ℝ) * ((n+(b+1)+s+1-1 : ℕ) : ℝ)) =
      ((n+(b+1)+s).choose s : ℝ) * ((n+b+1 : ℕ) : ℝ) := by
    simpa using congrArg (fun a : ℕ ↦ (a : ℝ)) h
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at he
  have hpos : (0 : ℝ) < (n+s).choose s := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left s n)
  unfold growthFactor
  push_cast
  field_simp
  linarith

theorem growthFactor_tendsto (s b : ℕ) :
    Tendsto (fun n ↦ growthFactor s n b) atTop (𝓝 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have ht := tendsto_add_mul_div_add_mul_atTop_nhds
      ((b+s+1 : ℕ) : ℝ) ((b+1 : ℕ) : ℝ) 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa only [one_mul, div_one, mul_one, growthFactor_succ, mul_div_assoc] using ih.mul ht

variable {Y Z M : Type} [Fintype Y] [Fintype Z] [Field M]
variable (K : Type) [Field K] [Algebra K M]

theorem growth_first (y : Y → M) (z : Z → M) (L P b : ℕ) :
    (finrank K (biSpan K y z (L+b) P) : ℝ) ≤
      (finrank K (biSpan K y z L P) : ℝ) * growthFactor (Fintype.card Y) L b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [growthFactor_succ, ← mul_div_assoc, ← mul_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    exact_mod_cast (by
      rw [show b+1+L = L+b+1 by omega,
        show b+Fintype.card Y+1+L = L+b+Fintype.card Y+1 by omega, ← Nat.add_assoc]
      exact Filtration.step K y z (L+b) P :
        finrank K (biSpan K y z (L+(b+1)) P) * (b+1+L) ≤
          finrank K (biSpan K y z (L+b) P) * (b+Fintype.card Y+1+L))

/-- Bidegree growth, with no genericity assumptions on the coordinates. -/
theorem growth (y : Y → M) (z : Z → M) (L P b c : ℕ) :
    (finrank K (biSpan K y z (L+b) (P+c)) : ℝ) / finrank K (biSpan K y z L P) ≤
      growthFactor (Fintype.card Y) L b * growthFactor (Fintype.card Z) P c := by
  rw [div_le_iff₀ (by exact_mod_cast biSpan_pos K y z L P), mul_comm (growthFactor _ _ _ * _),
    ← mul_assoc, biSpan_comm K y z (L+b)]
  refine (growth_first K z y P (L+b) c).trans ?_
  rw [biSpan_comm K z y P]
  exact mul_le_mul_of_nonneg_right (growth_first K y z L P b) (growthFactor_pos ..).le

/-- The two groups can be chosen at distinct times. -/
structure DegreeStages (s D d : ℕ) (δ : ℝ) where
  low : ℕ → ℕ
  mid : ℕ → ℕ
  start : low 0 = 0
  le_mid : ∀ i, low i ≤ mid i
  next : ∀ i, low (i+1) = mid i + D
  ratio : ∀ i, growthFactor s (mid i) (D+d*low i) ≤ Real.sqrt (1+δ)

theorem degreeStages (s D d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (DegreeStages s D d δ) := by
  have hh : 1 < Real.sqrt (1+δ) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have ex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ growthFactor s m (D+d*n) ≤ Real.sqrt (1+δ) := by
    exact ((eventually_ge_atTop n).and
      ((growthFactor_tendsto s (D+d*n)).eventually (ge_mem_nhds hh))).exists
  choose f hf hg using ex
  let l (i : ℕ) : ℕ := Nat.rec 0 (fun _ n ↦ f n + D) i
  exact ⟨⟨l, fun i ↦ f (l i), rfl, fun i ↦ hf _, fun i ↦ rfl, fun i ↦ hg _⟩⟩

theorem DegreeStages.monotone {s D d : ℕ} {δ : ℝ} (p : DegreeStages s D d δ) :
    Monotone p.low := by
  apply monotone_nat_of_le_succ
  intro n
  rw [p.next]
  exact (p.le_mid n).trans (Nat.le_add_right ..)

theorem stage_bound (y : Y → M) (z : Z → M) {D U d : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (p : DegreeStages (Fintype.card Y) D d δ)
    (q : DegreeStages (Fintype.card Z) U d δ) (i : ℕ) :
    (finrank K (biSpan K y z (p.low (i+1)+d*p.low i) (q.low (i+1)+d*q.low i)) : ℝ) ≤
      (1+δ) * finrank K (biSpan K y z (p.mid i) (q.mid i)) := by
  have h := growth K y z (p.mid i) (q.mid i) (D+d*p.low i) (U+d*q.low i)
  have e := mul_le_mul (p.ratio i) (q.ratio i) (growthFactor_pos ..).le (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (by linarith)] at e
  rw [p.next, q.next, Nat.add_assoc, Nat.add_assoc (q.mid i)]
  exact (div_le_iff₀ (by exact_mod_cast biSpan_pos K y z (p.mid i) (q.mid i))).mp (h.trans e)

end OrbitProof
