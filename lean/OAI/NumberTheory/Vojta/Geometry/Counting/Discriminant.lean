module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

/-- Logarithmic root discriminant d(F). -/
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

/-- Data of an arbitrary proper model used in defining the counting function.
No flatness assumptions. -/
structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

attribute [instance] ReductionModel.proper

namespace ReductionModel

variable {π : X ⟶ Sp K}

/-- Closure of D on the model. -/
def boundary (M : ReductionModel π) (D : Set X) : Set M.Y :=
  closure (M.j '' D)

variable {F : Type} [Field F] [NumberField F]

/-- Does x meet the boundary at w, excluding places over M.S?
We use existence of an extension; in fact when w is good there is
a unique extension and we are testing if its center is in the
closure. -/
def contact (M : ReductionModel π) (D : Set X) (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ M.S ∧
  ∃ y : M.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = M.j.pt x ∧
    y.support ∈ M.boundary D

/-- Reduced boundary count N^(1). Normalization: `absNorm` is
`#κ(w)`; divide by `[F:ℚ]`. Used away from D so sum is finite. -/
def count (M : ReductionModel π) (D : Set X) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if M.contact D x w then Real.log w.asIdeal.absNorm else 0) /
  Module.finrank ℚ F

end ReductionModel
end OAI.NumberTheory.Vojta.Geometry
