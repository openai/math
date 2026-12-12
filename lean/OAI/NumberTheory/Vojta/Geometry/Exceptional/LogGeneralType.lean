module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle

/-!
# Log general type and the geometric exceptional locus

Definitions from “The geometric exceptional locus” introducing Theorems B and C.

* `LogGeneral` means the log canonical bundle is big on some log resolution.
* `badUnion`, applied over an algebraically closed field, is exactly the union
  defining the exceptional locus there.
* `GeomLogGeneral` applies `LogGeneral` over the algebraic closure.
* `exceptional` is the image of `badUnion` from the algebraic closure.

Theorems about these definitions (in particular, independence of resolution
and compatibility of `exceptional` with extension to the algebraic closure)
are stated separately.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- X of log general type relative to D: on some log resolution f, the
log canonical bundle (using the reduced inverse image of D) is big. -/
def LogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolves π D f ∧ Big (logCanonical (f ≫ π) (f ⁻¹' D))

/-- Union of D with all positive-dimensional integral closed subvarieties
not inside D that fail to be of log general type relative to D.
Here `Nontrivial` (at least two points) expresses positive dimension
for an integral scheme. -/
def badUnion (π : X ⟶ Sp k) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : Nontrivial Y) (i : Y ⟶ X),
    IsClosedImmersion i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ LogGeneral (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

abbrev geomBase (k : Type) [Field k] : Sp (AlgebraicClosure k) ⟶ Sp k :=
  Sp.map (algebraMap k _)
abbrev geom (π : X ⟶ Sp k) := pullback π (geomBase k)
abbrev geomProj (π : X ⟶ Sp k) : geom π ⟶ X := pullback.fst _ _
abbrev geomπ (π : X ⟶ Sp k) : geom π ⟶ Sp (AlgebraicClosure k) := pullback.snd _ _

/-- X over the algebraic closure is of log general type relative to D. -/
def GeomLogGeneral (π : X ⟶ Sp k) (D : Set X) : Prop :=
  LogGeneral (geomπ π) (geomProj π ⁻¹' D)

/-- The descent E(X,D) of the geometric exceptional locus,
defined by taking image. -/
def exceptional (π : X ⟶ Sp k) (D : Set X) : Set X :=
  geomProj π '' badUnion (geomπ π) (geomProj π ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
