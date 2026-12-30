module

public import OrbitProof.Estimates.Outside
public import OrbitProof.Estimates.Product

/-! # Exact finite-place contribution of an integer column -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def abovePrimes (K : Type) [Field K] [NumberField K] (S : Finset ℕ) : Marks K :=
  ⟨(S.finite_toSet.preimage' (f := fun v : FinPlace K => v.resPrime.val)
    (fun p _ => FinPlace.finite_resPrime K p)).toFinset⟩

@[simp] theorem mem_abovePrimes {S : Finset ℕ} (v : FinPlace K) :
    v ∈ (abovePrimes K S).finite ↔ v.resPrime.val ∈ S := by
  simp [abovePrimes]

def finiteWeight (S : Marks K) (x : K) : ℝ :=
  ∏ v ∈ S.finite, v.abv x ^ (Place.fin v).weight

theorem finiteWeight_nonneg (S : Marks K) (x : K) : 0 ≤ finiteWeight S x :=
  prod_nonneg fun _ _ => rpow_nonneg (AbsoluteValue.nonneg _ _) _

theorem finiteWeight_int_le_one (S : Marks K) (a : ℤ) : finiteWeight S (a : K) ≤ 1 := by
  exact prod_le_one₀ (fun v _ => rpow_nonneg (v.abv.nonneg _) _)
    (fun v _ => rpow_le_one (v.abv.nonneg _) ((FinPlace.isIntegral_iff _).mp
      (isIntegral_intCast a) v) (Place.fin v).weight_pos.le)

theorem finiteWeight_mono {s S : Marks K} (hs : s.finite ⊆ S.finite) (a : ℤ) :
    finiteWeight S (a : K) ≤ finiteWeight s (a : K) := by
  rw [finiteWeight, ← prod_sdiff hs]
  exact mul_le_of_le_one_left (finiteWeight_nonneg s _)
    (finiteWeight_int_le_one ⟨S.finite \ s.finite⟩ a)

theorem marked_nat (S : Marks K) (d : ℕ) :
    marked S (d : K) = d * finiteWeight S (d : K) := by
  change (∏ v : S, v.val.abv (d : K) ^ v.val.weight) = _
  rw [S.prod]
  refine congrArg₂ (· * ·) ?_ ?_
  · have hv (v : InfinitePlace K) : (Place.inf v).abv (d : K) = d := by
      exact v.map_natCast d
    simp only [hv]
    rw [← Real.rpow_sum_of_nonneg (Nat.cast_nonneg _) (fun v _ => (Place.inf v).weight_pos.le),
      Place.sum_weight_inf, rpow_one]
  · exact Finset.prod_attach S.finite (fun v => v.abv (d : K) ^ (Place.fin v).weight)

theorem other_prime (v : FinPlace K) {p : ℕ} (hp : p.Prime) (hne : v.resPrime.val ≠ p) :
    v.abv (p : K) = 1 := by
  simpa using (v.abv_eq_one_iff p).mpr ((v.prime_mem_iff _ hp).not.mpr hne)

def primePart (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, p ^ (n.factorization p)

theorem primePart_cast (S : Finset ℕ) (n : ℕ) :
    (primePart S n : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (n.factorization p) := by
  simp [primePart]

theorem primePart_unit {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ)
    (v : FinPlace K) (hv : v.resPrime.val ∉ S) :
    v.abv (primePart S n : K) = 1 := by
  rw [primePart, Nat.cast_prod, map_prod]
  apply prod_eq_one
  intro p hp
  have hne : v.resPrime.val ≠ p := fun e => hv (e.symm ▸ hp)
  rw [Nat.cast_pow, map_pow, other_prime v (hs p hp) hne, one_pow]

theorem primePart_local (S : Finset ℕ) {a : ℤ} (ha : a ≠ 0)
    (v : FinPlace K) (hv : v.resPrime.val ∈ S) :
    v.abv (primePart S a.natAbs : K) = v.abv (a : K) := by
  let n := a.natAbs
  have h : n ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hn : primePart (S ∪ n.factorization.support) n = n := by
    apply Eq.trans _ (Nat.prod_factorization_pow_eq_self h)
    symm
    exact prod_subset subset_union_right fun p _ hp => by
      simp only [Finsupp.notMem_support_iff.mp hp, pow_zero]
  have he : v.abv (n : K) = v.abv (a : K) := by
    rcases Int.natAbs_eq a with he | he
    · simpa [n] using congrArg (fun z : ℤ => v.abv (z : K)) he.symm
    · simpa [n] using congrArg (fun z : ℤ => v.abv (z : K)) he.symm
  refine Eq.trans ?_ (show v.abv (primePart (S ∪ n.factorization.support) n : K) =
    v.abv (a : K) by rw [hn, he])
  simp only [primePart, Nat.cast_prod, map_prod]
  apply prod_subset subset_union_left
  intro p hp hps
  have hprime := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left hps)
  rw [Nat.cast_pow, map_pow, other_prime v hprime (fun e => hps (e ▸ hv)), one_pow]

/-- Grouping the marked finite places over the specified rational primes
gives the exact quotient, independently of the number field. -/
theorem finiteWeight_eq (K : Type) [Field K] [NumberField K] {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) {a : ℤ} (ha : a ≠ 0) :
    finiteWeight (abovePrimes K S) (a : K) = out S a / ‖a‖ := by
  let d := primePart S a.natAbs
  let s := abovePrimes K S
  have hd : (0 : ℝ) < d := by
    rw [show d = primePart S a.natAbs from rfl, primePart_cast]
    exact zero_lt_one.trans_le (denominator_ge_one _ _)
  have hd' : (d : K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by exact_mod_cast hd.ne')
  have h := marked_eq_one s hd' (by
    rintro (v|v) hv
    · exact False.elim (hv (s.mem_inf v))
    · exact primePart_unit hs _ v (fun he => hv ((s.mem_fin _).mpr ((mem_abovePrimes v).mpr he))))
  rw [marked_nat] at h
  have he : finiteWeight s (d : K) = finiteWeight s (a : K) := by
    apply prod_congr rfl
    intro v hv
    rw [show v.abv (d : K) = v.abv (a : K) from
      primePart_local S ha v ((mem_abovePrimes v).mp hv)]
  rw [he] at h
  change finiteWeight s (a : K) = _
  rw [out, ite_eq_right ha, ← primePart_cast, norm_int_natAbs]
  have hn : (a.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr ha
  change _ = (a.natAbs : ℝ) / (d : ℝ) / (a.natAbs : ℝ)
  rw [div_right_comm, div_self hn, eq_div_iff hd.ne', mul_comm]
  exact h

end OrbitProof
