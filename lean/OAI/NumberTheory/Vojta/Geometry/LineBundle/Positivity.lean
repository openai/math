module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Big line bundles

We work with actual mathlib schemes in universe zero (fields/rings in `Type`),
using `Transcendence.Geo`'s stalkwise-framed line bundles.
-/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

/-- Big line bundle on a proper integral variety. Affine principal open criterion:
a positive power has a section with nonempty affine nonvanishing locus.
This definition works too on not necessarily projective varieties. -/
def Big (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L ^ n).Reg s ∧ (∃ x, IsUnit (s x)) ∧ IsAffineOpen (X.unitOpen s)

/-- Line bundle with a section nonzero somewhere (intended for integral X). -/
def Eff (L : X.Line) : Prop :=
  ∃ s : X.Raw, L.Reg s ∧ ∃ x, IsUnit (s x)

/-- Line bundle with some positive power effective. -/
def QEff (L : X.Line) : Prop :=
  ∃ n : ℕ, 0 < n ∧ Eff (L ^ n)

end OAI.NumberTheory.Vojta.Geometry
