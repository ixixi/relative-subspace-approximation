module

public import Mathlib

/-!
# Specialization on the right of a tensor product

A finitely generated domain over an algebraically closed field has enough
rational points to avoid the zero set of any given nonzero element. Apply
this to the product of two chosen coordinates. The specialization is only
defined on a finitely generated algebra, never on the full right field.
-/

public section

namespace OrbitProof

open scoped TensorProduct

/-- A rational point at which the prescribed element survives. -/
theorem specialize_ne_zero (k : Type*) [Field k] [IsAlgClosed k]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {a : A} (ha : a ≠ 0) : ∃ f : A →ₐ[k] k, f a ≠ 0 := by
  have hj := isJacobsonRing_of_finiteType (A := k) (B := A)
  have h : a ∉ (⊥ : Ideal A).jacobson := by
    rw [isJacobsonRing_iff_prime_eq.mp hj ⊥ inferInstance, Ideal.mem_bot]
    exact ha
  rw [Ideal.jacobson, Ideal.mem_sInf] at h
  obtain ⟨m, hm, hma⟩ := not_forall₂.mp h
  have : m.IsMaximal := hm.2
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let g : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  exact fun e => hma (Ideal.Quotient.eq_zero_iff_mem.mp
    (g.injective (e.trans (map_zero g).symm)))

section
variable {k Ω A B ι : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Applying a homomorphism on the right acts coordinatewise in any fixed
basis of the left field. -/
theorem right_map_coord [DecidableEq ι] (b : Module.Basis ι k Ω)
    (f : A →ₐ[k] B) (x : Ω ⊗[k] A) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft b
      (Algebra.TensorProduct.map (AlgHom.id k Ω) f x) i =
        f (TensorProduct.equivFinsuppOfBasisLeft b x i) := by
  induction x with
  | tmul u v => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private theorem finite_tensor_mul_ne_zero [IsAlgClosed k] [IsDomain A]
    [Algebra.FiniteType k A] {x y : Ω ⊗[k] A} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis k Ω
  let c := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  obtain ⟨i, hi⟩ : ∃ i, c x i ≠ 0 := by
    by_contra! h
    exact hx (c.injective (by ext j; simp [h]))
  obtain ⟨j, hj⟩ : ∃ j, c y j ≠ 0 := by
    by_contra! h
    exact hy (c.injective (by ext l; simp [h]))
  obtain ⟨f, hf⟩ := specialize_ne_zero k (mul_ne_zero hi hj)
  let g := Algebra.TensorProduct.map (AlgHom.id k Ω) f
  let φ := Algebra.TensorProduct.rid k k Ω
  intro h
  have he : φ (g x) * φ (g y) = 0 := by rw [← map_mul, ← map_mul, h, map_zero, map_zero]
  rw [map_mul, ← right_map_coord b f x i, ← right_map_coord b f y j] at hf
  rcases mul_eq_zero.mp he with e | e
  · have h0 : g x = 0 := φ.injective (e.trans (map_zero φ).symm)
    exact hf (by rw [show Algebra.TensorProduct.map (AlgHom.id k Ω) f x = 0 from h0,
      map_zero, Finsupp.zero_apply, zero_mul])
  · have h0 : g y = 0 := φ.injective (e.trans (map_zero φ).symm)
    exact hf (by rw [show Algebra.TensorProduct.map (AlgHom.id k Ω) f y = 0 from h0,
      map_zero, Finsupp.zero_apply, mul_zero])

end

/-- DOM. No embedding of either field into the other is assumed. -/
theorem tensorDomain (k Ω L : Type*) [Field k] [IsAlgClosed k] [Field Ω] [Field L]
    [Algebra k Ω] [Algebra k L] : IsDomain (Ω ⊗[k] L) := by
  classical
  suffices NoZeroDivisors (Ω ⊗[k] L) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y h
  by_contra! hne
  obtain ⟨s, a, b, hx⟩ := TensorProduct.exists_sum_tmul_eq x
  obtain ⟨t, c, d, hy⟩ := TensorProduct.exists_sum_tmul_eq y
  let S := Set.range b ∪ Set.range d
  let A := Algebra.adjoin k S
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range b).union (Set.finite_range d))
  let g := Algebra.TensorProduct.map (AlgHom.id k Ω) A.val
  let u : Ω ⊗[k] A := ∑ i, a i ⊗ₜ[k] (⟨b i, Algebra.subset_adjoin
    (show b i ∈ S from Or.inl ⟨i, rfl⟩)⟩ : A)
  let v : Ω ⊗[k] A := ∑ i, c i ⊗ₜ[k] (⟨d i, Algebra.subset_adjoin
    (show d i ∈ S from Or.inr ⟨i, rfl⟩)⟩ : A)
  have hgu : g u = x := by simp [g, u, hx]
  have hgv : g v = y := by simp [g, v, hy]
  have hu : u ≠ 0 := fun e => hne.1 (hgu.symm.trans (e ▸ map_zero g))
  have hv : v ≠ 0 := fun e => hne.2 (hgv.symm.trans (e ▸ map_zero g))
  have hg : Function.Injective g := Module.Flat.lTensor_preserves_injective_linearMap
    (M := Ω) A.val.toLinearMap Subtype.val_injective
  exact finite_tensor_mul_ne_zero hu hv (hg (by rw [map_mul, hgu, hgv, h, map_zero]))

end OrbitProof
