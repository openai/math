module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Weil heights

We use an intrinsic local description of absolute logarithmic Weil
heights. On integral proper varieties over number fields we prove that
this description is valid, i.e. iff the height differs by bounded error
from the model/archimedean formula of [CV, §2.1]; that such heights/model
data always exist; and the Weil height machine properties, including
agreement with projective coordinates up to bounded error. The definition
does not require properties of a height machine as hypotheses.

Fix stalkwise bases as in the representation of line bundles
`Transcendence.Geo.Proj.Line`. A local metric in minus logarithmic
notation is specified by giving the "price" of the distinguished
(stalkwise basis) vector of the line of any F-point at any place.
We ask that the minus log norm of any local *frame* be adelically
bounded where that frame stays valid. To formulate the latter condition
cleanly, test on ultrafilters: "stays valid" means the frame is defined
and nonvanishing at the center obtained from properness.

Our height functions themselves are on scheme points (used only on closed
points when proper over a number field); this is portable across different
fields of definition and geometric points over the same closed point.
Statements involving such functions with O(1) error apply equally after
arbitrary bounded changes (even depending on the geometric point).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

/-- A log-scale adelic bound, i.e. finitely supported on places of ℚ. -/
abbrev PlaceBound := Option Nat.Primes →₀ ℝ

/-- The center of a family of points along an ultrafilter and chosen
places. Regular functions there are those we test for boundedness
(bounded by a constant if the underlying rational place is fixed,
bounded by 1 if it moves to infinity in the set of finite primes);
the germ at the center is a unit iff we also have a positive lower
bound (again, 1 with moving prime).
-/
structure IsCenter {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (v : ∀ i, Place (F i)) (c : X) : Prop where
  support : Tendsto (fun i => (x i).support) u (𝓝 c)
  upper {s : X.Raw} (hs : X.RegAt c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)
  unit_iff {s : X.Raw} (hs : X.RegAt c s) :
    IsUnit (s c) ↔
      ∃ C : PlaceBound, ∀ᶠ i in u, Real.exp (-(C (v i).base)) ≤ (v i).abv ((x i).eval s)

/-- A (weak) height metric. -/
structure HeightMetric (L : X.Line) where
  price {F : Type} [Field F] [NumberField F] : X.pt F → Place F → ℝ
  frame {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    {c : X} (h : IsCenter u x v c) {s : X.Raw} (hs : L.RegAt c s) (hs' : IsUnit (s c)) :
    ∃ C : PlaceBound, ∀ᶠ i in u,
      |price (x i) (v i) - Real.log ((v i).abv ((x i).eval s))| ≤ C (v i).base

/-- Global height formula. We prove (elsewhere) finite support for any HeightMetric;
place absolute values extend standard absolute values on ℚ, so the weights
are local degrees divided by absolute degree. -/
def HeightMetric.height {L : X.Line} (m : HeightMetric L)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) : ℝ :=
  ∑ᶠ v : Place F, v.weight * m.price x v

/-- Absolute logarithmic Weil height for a line bundle. -/
def IsWeil (L : X.Line) (h : X → ℝ) : Prop :=
  ∃ (m : HeightMetric L) (C : ℝ), ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
    |h x.support - m.height x| ≤ C

end OAI.NumberTheory.Vojta.Geometry
