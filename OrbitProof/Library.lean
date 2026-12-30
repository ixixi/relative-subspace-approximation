module

public import OrbitProof.Input.Periods
public import OrbitProof.Algebra.Full
public import OrbitProof.Orbit.Places

/-!
# Separation for the field of curve periods

This is the interface used by the paper on rounded powers. Both inputs to
the separation theorem are specified here, including the embedding of the
curve periods in the complex numbers.
-/

public section

namespace OrbitProof

open OAI.NumberTheory.Transcendence

theorem periodST : ST Curves.periodField :=
  st_of_generalProjective curvePeriodProjective

theorem periodSeparation : Curves.periodField.LinearDisjoint orbitField :=
  separation periodST

theorem periodSeparationFull :
    Curves.periodField.LinearDisjoint orbitField ∧
    (composite Curves.periodField).LinearDisjoint orbitClosure ∧
    composite Curves.periodField ⊓ orbitClosure = ⊥ :=
  separationFull periodST

end OrbitProof
