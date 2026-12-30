module

public import OrbitProof.Orbit.Basic
public import OAI.NumberTheory.Transcendence.Arith.SUnit

/-!
# Encoding the finite places by a single integer

Every element supported at the given places becomes a unit after
inverting one integer depending only on the set of places. Conversely,
the product-formula estimates use the places where this integer fails
to be a unit.
-/

public section

namespace OrbitProof

open OAI.NumberTheory.Transcendence.Arith

variable {F : IntermediateField ℚ ℂ} [NumberField F]

private theorem denom_dvd_power {S : Set Nat.Primes} {m d : ℕ}
    (hm : ∀ p ∈ S, p.val ∣ m) (hd : d ∈ SDenoms S) : ∃ a : ℕ, d ∣ m^a := by
  induction hd using Submonoid.closure_induction with
  | mem d h =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨1, by simpa using hm p hp⟩
  | one => exact ⟨0, one_dvd _⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ih'
    exact ⟨a+b, by rw [pow_add]; exact mul_dvd_mul ha hb⟩

omit [NumberField F] in
private theorem integral_clear {d m : ℕ} {x : F} (hdm : d ∣ m)
    (hi : IsIntegral ℤ ((d : F) * x)) : IsIntegral ℤ ((m : ℂ) * (x : ℂ)) := by
  obtain ⟨q, rfl⟩ := hdm
  rw [Nat.cast_mul, mul_comm (d : ℂ), mul_assoc]
  exact (isIntegral_natCast q).mul (by simpa using hi.map F.val)

/-- The same integer works for all columns and for all scales. -/
theorem integer_of_places (s : Finset (FinPlace F)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : F, x ≠ 0 → (∀ v : FinPlace F, v ∉ s → v.abv x = 1) →
      IsAuxUnit m (x : ℂ) := by
  classical
  let S := s.image FinPlace.resPrime
  let m := ∏ p ∈ S, p.val
  have hm : ∀ p ∈ (S : Set Nat.Primes), p.val ∣ m :=
    fun p hp => Finset.dvd_prod_of_mem _ hp
  refine ⟨m, Finset.prod_pos (fun p _ => p.property.pos), fun x hx hu => ?_⟩
  have h (v : FinPlace F) (hv : v.resPrime ∉ S) : v.abv x = 1 :=
    hu v (fun h => hv (Finset.mem_image_of_mem _ h))
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp
    (show x ∈ SIntegers F S from fun v hv => (h v hv).le)
  obtain ⟨d', hd', hi'⟩ := mem_SIntegers_iff_exists.mp
    (show x⁻¹ ∈ SIntegers F S from fun v hv => by rw [map_inv₀, h v hv, inv_one])
  obtain ⟨a, ha⟩ := denom_dvd_power hm hd
  obtain ⟨b, hb⟩ := denom_dvd_power hm hd'
  refine ⟨by simpa using hx, a+b, ?_, ?_⟩
  · simpa using integral_clear (ha.trans (pow_dvd_pow m (Nat.le_add_right a b))) hi
  · simpa using integral_clear (hb.trans (pow_dvd_pow m (Nat.le_add_left b a))) hi'

end OrbitProof
