module

public import Mathlib

/-! A characteristic-zero Wronskian criterion. A relation between the
columns gives, after differentiation and elimination of one term, a
relation on a smaller set. The original kernel is therefore stable
under differentiation. -/

@[expose] public noncomputable section

namespace OrbitProof.Wr

open Polynomial Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} {p : ι → K[X]}

def jetRelation (p : ι → K[X]) (s : Finset ι) (a : ι → K[X]) : Prop :=
  ∀ r : ℕ, r < s.card → ∑ i ∈ s, a i * derivative^[r] (p i) = 0

omit [CharZero K] in
theorem constant_relation (hp : LinearIndependent K p) {s : Finset ι} {a : ι → K[X]}
    (ha : jetRelation p s a) (hc : ∀ i ∈ s, a i = C ((a i).coeff 0)) : ∀ i ∈ s, a i = 0 := by
  intro j hj
  have hs := ha 0 (Finset.card_pos.mpr ⟨j, hj⟩)
  have h0 : ∑ i ∈ s, (a i).coeff 0 • p i = 0 := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans hs
    rw [Polynomial.smul_eq_C_mul, ← hc i hi]
    rfl
  have hj' := linearIndependent_iff'.mp hp _ _ h0 j hj
  exact (hc j hj).trans (by rw [hj', map_zero])

theorem jet_independent (hp : LinearIndependent K p) (s : Finset ι) (a : ι → K[X])
    (ha : jetRelation p s a) : ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.eraseInduction generalizing a with
  | _ s ih =>
    have hd (b : ι → K[X]) (hb : jetRelation p s b) :
        jetRelation p s (fun i => derivative (b i)) := by
      by_cases hz : ∀ j ∈ s, b j = 0
      · intro r _
        exact Finset.sum_eq_zero (fun i hi => by simp [hz _ hi])
      push Not at hz
      obtain ⟨j, hj, hj'⟩ := hz
      let c (i : ι) := b j * derivative (b i) - derivative (b j) * b i
      have hc : jetRelation p (s.erase j) c := by
        intro r hr
        rw [Finset.card_erase_of_mem hj] at hr
        have h1 := congrArg derivative (hb r (by omega))
        simp only [derivative_sum, derivative_mul, Finset.sum_add_distrib, map_zero,
          ← Function.iterate_succ_apply'] at h1
        rw [hb (r+1) (by omega), add_zero] at h1
        have h2 := s.sum_erase_add (fun i => c i * derivative^[r] (p i)) hj
        have hcj : c j = 0 := by unfold c; ring
        rw [hcj, zero_mul, add_zero] at h2
        rw [h2]
        simp only [c, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, hb r (by omega), mul_zero, mul_zero, sub_zero]
      have hprop (i : ι) (hi : i ∈ s) :
          b j * derivative (b i) = derivative (b j) * b i := by
        by_cases he : i = j
        · rw [he, mul_comm]
        exact sub_eq_zero.mp (ih j hj c hc i (Finset.mem_erase.mpr ⟨he, hi⟩))
      intro r hr
      apply mul_left_cancel₀ hj'
      rw [Finset.mul_sum, mul_zero]
      calc
        _ = derivative (b j) * ∑ i ∈ s, b i * derivative^[r] (p i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i hi => by rw [← mul_assoc, hprop i hi, mul_assoc])
        _ = 0 := by rw [hb r hr, mul_zero]
    suffices ∀ N : ℕ, (∀ i ∈ s, (a i).natDegree ≤ N) → ∀ i ∈ s, a i = 0 by
      exact this (s.sup (fun i => (a i).natDegree)) (fun i hi => Finset.le_sup (f := fun i => (a i).natDegree) hi)
    intro N
    induction N generalizing a with
    | zero =>
      exact fun h => constant_relation hp ha (fun i hi => eq_C_of_natDegree_le_zero (h i hi))
    | succ N ihN =>
      intro h
      have h0 := ihN _ (hd a ha) (fun i hi => (natDegree_derivative_le (a i)).trans
        (Nat.sub_le_iff_le_add.mpr (h i hi)))
      exact constant_relation hp ha (fun i hi => eq_C_of_derivative_eq_zero (h0 i hi))

def jets {n : ℕ} (P : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  Matrix.of fun i j => hasseDeriv i.val (P j)

theorem jets_det_ne_zero {n : ℕ} {P : Fin n → K[X]} (hP : LinearIndependent K P) :
    (jets P).det ≠ 0 := by
  intro h
  obtain ⟨a, ha, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrel : jetRelation P Finset.univ a := by
    intro i hi
    rw [Finset.card_univ, Fintype.card_fin] at hi
    have h0 := congrFun hz ⟨i,hi⟩
    simp only [mulVec, dotProduct, jets, Matrix.of_apply, Pi.zero_apply] at h0
    rw [← factorial_smul_hasseDeriv]
    simp only [LinearMap.smul_apply]
    simp only [nsmul_eq_mul]
    calc
      _ = (i.factorial : K[X]) * ∑ j, hasseDeriv i (P j) * a j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [h0, mul_zero]
  exact ha (funext fun i => jet_independent hP _ a hrel i (Finset.mem_univ _))

theorem jets_eval_det {n : ℕ} {P : Fin n → K[X]} (hP : LinearIndependent K P)
    {L : Type*} [Field L] [Algebra K L] {x : L} (hx : Transcendental K x) :
    ((jets P).map (aeval x)).det ≠ 0 := by
  have h : aeval x (jets P).det ≠ 0 := fun he => hx ⟨_, jets_det_ne_zero hP, he⟩
  rw [AlgHom.map_det] at h
  exact h

end OrbitProof.Wr
