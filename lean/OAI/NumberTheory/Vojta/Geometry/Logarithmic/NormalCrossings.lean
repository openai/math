module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs

/-!
# Normal crossings

We encode reduced boundaries by closed subsets, and use "NC" for normal crossings
(including the possible self-crossings), "SNC" for *simple* normal crossings.
Over a field these are the hypotheses on the divisor in Theorem A and on
the resolutions used to define E and τ, respectively.

`AlgebraicGeometry.Scheme.Hom.SNC` specifies a strictly normal crossing family
of closed subschemes in terms of relative coordinate systems. The labels meeting
any point are each locally cut out by one coordinate (different coordinates in
one partial coordinate system), where partial coordinate systems have the smooth
lifting property; equivalently one may use subsets of full étale coordinate systems.

Thus our `SNC` means the closed set is the union of a finite such family of
coordinate divisors. `NC` means this holds étale locally.
Over a field we will prove in particular that the reduced structure of an NC
closed set is an effective Cartier divisor; we use this divisor to form
the log canonical bundle.

Both notions allow the empty boundary.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Simple normal crossings for a closed set (`f` smooth is part of this). -/
def SNC (f : X ⟶ S) (D : Set X) : Prop :=
  ∃ (ι : Type) (I : ι → X.IdealSheafData), f.SNC I ∧ ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support

/-- (Geometric) normal crossings, i.e. SNC étale locally. -/
def NC (f : X ⟶ S) (D : Set X) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
    Etale p ∧ x ∈ Set.range p ∧ SNC (p ≫ f) (p ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
