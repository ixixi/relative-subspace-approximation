module

public import OrbitProof.Orbit.Polynomial

/-!
# Simultaneous approximations

A compositum, paired choices from the two finite lists, and the product
of the two denominators suffice. The error of each component is unchanged.
-/

@[expose] public noncomputable section

namespace OrbitProof

open MvPolynomial Filter NumberField IntermediateField

variable {F G : IntermediateField ℚ ℂ} {m n D U D' U' : ℕ}
  {Y Z Y' Z' ι κ : Type} {δ C C' σ A : ℝ} {u : ι → ℂ} {v : κ → ℂ}

theorem IsAuxUnit.of_dvd {x : ℂ} (hx : IsAuxUnit m x) (hm : m ∣ n) : IsAuxUnit n x := by
  obtain ⟨r, rfl⟩ := hm
  obtain ⟨hx, a, h, h'⟩ := hx
  have hr : IsIntegral ℤ ((r : ℂ)^a) := (isIntegral_natCast (R := ℤ) r).pow a
  refine ⟨hx, a, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_comm (m : ℂ), mul_pow, mul_assoc]
    exact hr.mul h
  · rw [Nat.cast_mul, mul_comm (m : ℂ), mul_pow, mul_assoc]
    exact hr.mul h'

theorem IsAux.of_dvd {z : ℕ → ℂ} {N : ℕ → ℝ} (h : IsAux m N z) (hm : m ∣ n) :
    IsAux n N z := by
  rcases h with ⟨C, h⟩ | h
  · refine Or.inl ⟨C, ?_⟩
    filter_upwards [h] with i hi
    exact ⟨hi.1.of_dvd hm, hi.2⟩
  · exact Or.inr h

namespace Formula

def extend (P : Formula F Y Z ι) (h : F ≤ G) (a : Y → Y') (b : Z → Z') :
    Formula G Y' Z' ι :=
  ⟨transportPoly (inclusion h).toRingHom a b P.den,
   fun i => transportPoly (inclusion h).toRingHom a b (P.num i)⟩

theorem Bounded.extend {P : Formula F Y Z ι} (hp : P.Bounded D U)
    {a : Y → Y'} {b : Z → Z'} (h : F ≤ G) (ha : Function.Injective a)
    (hb : Function.Injective b) : (P.extend h a b).Bounded D U :=
  ⟨hp.1.transport _ ha hb, fun i => (hp.2 i).transport _ ha hb⟩

theorem Approx.extend {P : Formula F Y Z ι} {y : Y → F} {z : Z → F}
    (hp : P.Approx y z u δ) (h : F ≤ G) (a : Y → Y') (b : Z → Z')
    (y' : Y' → G) (z' : Z' → G) (ha : ∀ i, y' (a i) = inclusion h (y i))
    (hb : ∀ j, z' (b j) = inclusion h (z j)) :
    (P.extend h a b).Approx y' z' u δ := by
  have e := eval_transportPoly (inclusion h).toRingHom a b y z y' z' ha hb
  simp only [Approx, Formula.extend, e]
  exact ⟨(map_ne_zero _).mpr hp.1, hp.2⟩

def joint (P : Formula F Y Z ι) (Q : Formula F Y Z κ) : Formula F Y Z (ι ⊕ κ) :=
  ⟨P.den * Q.den, Sum.elim (fun i => P.num i * Q.den) (fun j => P.den * Q.num j)⟩

theorem Bounded.joint {P : Formula F Y Z ι} {Q : Formula F Y Z κ}
    (hp : P.Bounded D U) (hq : Q.Bounded D' U') : (P.joint Q).Bounded (D+D') (U+U') := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  rintro (i|j)
  · exact (hp.2 i).mul hq.1
  · exact hp.1.mul (hq.2 j)

theorem Approx.joint {P : Formula F Y Z ι} {Q : Formula F Y Z κ} {y : Y → F} {z : Z → F}
    (hp : P.Approx y z u δ) (hq : Q.Approx y z v δ) :
    (P.joint Q).Approx y z (Sum.elim u v) δ := by
  have hP : (eval (Sum.elim y z) P.den : ℂ) ≠ 0 := by simpa using hp.1
  have hQ : (eval (Sum.elim y z) Q.den : ℂ) ≠ 0 := by simpa using hq.1
  simp only [Formula.joint, Approx, map_mul]
  refine ⟨mul_ne_zero hp.1 hq.1, ?_⟩
  rintro (i|j)
  · simpa only [Sum.elim_inl, map_mul, IntermediateField.coe_mul, mul_div_mul_right _ _ hQ]
      using hp.2 i
  · simpa only [Sum.elim_inr, map_mul, IntermediateField.coe_mul, mul_div_mul_left _ _ hP]
      using hq.2 j

end Formula

theorem Approximates.joint (hu : Approximates F m Y D C σ A u)
    (hv : Approximates G n Y' D' C' σ A v) (hs : 0 < σ) :
    Approximates (F ⊔ G) (m*n) (Y ⊕ Y') (D+D') (max C C') σ A (Sum.elim u v) := by
  obtain ⟨Z, T, _, _, U, P, t, y, z, hb, hz, ha⟩ := hu
  obtain ⟨Z', T', _, _, U', P', t', y', z', hb', hz', ha'⟩ := hv
  let f := inclusion (le_sup_left : F ≤ F ⊔ G)
  let g := inclusion (le_sup_right : G ≤ F ⊔ G)
  let yy (i : ℕ) := Sum.elim (f ∘ y i) (g ∘ y' i)
  let zz (i : ℕ) := Sum.elim (f ∘ z i) (g ∘ z' i)
  refine ⟨Z ⊕ Z', T × T', inferInstance, inferInstance, U + U',
    fun j => ((P j.1).extend le_sup_left Sum.inl Sum.inl).joint
      ((P' j.2).extend le_sup_right Sum.inr Sum.inr),
    fun i => (t i, t' i), yy, zz, ?_, ?_, ?_⟩
  · intro j
    exact ((hb j.1).extend le_sup_left Sum.inl_injective Sum.inl_injective).joint
      ((hb' j.2).extend le_sup_right Sum.inr_injective Sum.inr_injective)
  · rintro (j|j)
    · exact (hz j).of_dvd (dvd_mul_right m n)
    · exact (hz' j).of_dvd (dvd_mul_left n m)
  · filter_upwards [ha, ha'] with i hi hi'
    refine ⟨?_, ?_⟩
    · rintro (j|j)
      · exact (hi.1 j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (Nat.cast_nonneg _))
      · exact (hi'.1 j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (Nat.cast_nonneg _))
    · exact (hi.2.extend le_sup_left Sum.inl Sum.inl (yy i) (zz i)
        (fun _ => rfl) (fun _ => rfl)).joint
        (hi'.2.extend le_sup_right Sum.inr Sum.inr (yy i) (zz i) (fun _ => rfl) (fun _ => rfl))

theorem Admissible.joint (hu : Admissible u) (hv : Admissible v) : Admissible (Sum.elim u v) := by
  obtain ⟨F, _, _, m, hm, Y, _, D, C, hc, h⟩ := hu
  obtain ⟨G, _, _, n, hn, Y', _, D', C', hc', h'⟩ := hv
  refine ⟨F ⊔ G, {}, {}, m*n, mul_pos hm hn, Y ⊕ Y', inferInstance, D+D', max C C',
    hc.trans_le (le_max_left _ _), ?_⟩
  intro σ hs hs' A hA
  exact (h σ hs hs' A hA).joint (h' σ hs hs' A hA) hs

end OrbitProof
