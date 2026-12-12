module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecGeometry

/-!
# Preprocessor for "full cohomology" inputs

Auxiliary check for effectivity in the measurement theorem (paper 1 thm:M).
If using even the **whole** cohomology of a smooth projective scheme, all
degrees together, this gives the effective range bound to start producing
that input as a finite sum. Statement in both input formats.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry Effective Codec

/-- Zero outside degrees 0 through n. -/
def DegreeBound (X : SchFT ℚ) (n : ℕ) : Prop :=
  ∀ i : ℤ, i < 0 ∨ n < i →
    Subsingleton ((Cell.single X).HB (Sp.pt (algebraMap ℚ ℂ)) ℚ i)

/-- Find a degree bound, even without smoothness and projectivity. -/
structure EffectiveDegreeBound : Prop where
  internal : Can (ALL (X : SchFT ℚ) [AGFrame X],
    schemeData X ⟶ₑ FIND n, DegreeBound X n)
  external : Codec.Algorithm
    (fun X : DSch ℚ => .scheme .rat X.obj)
    (fun X => provide fun n => require (DegreeBound X.obj n) (.nat n))

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
