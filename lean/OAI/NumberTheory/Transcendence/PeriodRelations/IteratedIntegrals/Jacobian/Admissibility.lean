module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Periods
public import OAI.NumberTheory.Transcendence.AGp.Albanese
public import OAI.NumberTheory.Transcendence.Exponential.Heights.SimpleVarieties

/-!
# Jacobian criterion for admissibility

Use any Jacobian via the Albanese universal property
(`MixedTate.AV.Trace.Albanese`). SEVEN Paper 5 holonomy:admissible, and
simple Jacobian case of the intro.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open AGp Exponential.Heights

/-- Jacobian with Abel map, normalized at `x`. -/
structure Jacobian (Y : Curve) where
  x : Y.P
  A : AGp (Sp qbar)
  j : Y.X ⟶ A.alg
  isUniversal : IsAlbanese (Y.X.ratEquiv x) A j

namespace Jacobian

attribute [local irreducible] DiffSpace.sections

/-- Global regular differentials. -/
def Forms (X : SchFT qbar) : Type :=
  ((Geo.NΓ qbar).obj (.op X)).E 1

instance (X : SchFT qbar) : AddCommGroup (Forms X) := by unfold Forms; infer_instance
instance (X : SchFT qbar) : Module qbar (Forms X) :=
  (Cx.Scalar.inst (R := qbar) (X := (Geo.NΓ qbar).obj (.op X)) 1)

/-- Pullback. -/
def pull {X Z : SchFT qbar} (f : X ⟶ Z) : Forms Z →ₗ[qbar] Forms X :=
  ((Geo.NΓ qbar).map f.op).fLinear (Cx.ScalarF.linear (R := qbar) f.op) 1

variable {Y : Curve} (J : Jacobian Y)

lemma av : J.A.AbVar := J.isUniversal.av

/-- Pullback by Abel map. -/
def forms : Forms J.A.alg →ₗ[qbar] Y.Form := pull J.j

end Jacobian

namespace Curve

open Jacobian

/-- There is a simple Jacobian. (Criterion applies at any normalization.) -/
def SimpleJacobian (Y : Curve) : Prop :=
  ∃ J : Jacobian Y, SimpleAV J.A

/-- Availability and uniqueness, form identification and criterion for
admissibility. Invariance expressed by pullback under addition. All over
`qbar`. -/
class AdmissibleCriterion : Prop where
  nonempty (Y : Curve) : Nonempty (Jacobian Y)
  pointed {Y : Curve} (x : Y.P) : ∃ J : Jacobian Y, J.x = x
  unique {Y : Curve} (J K : Jacobian Y) :
    ∃! e : J.A ≅ K.A,
      J.j ≫ e.hom.alg = K.A.center (Y.X.ratEquiv J.x) K.j
  invariant {Y : Curve} (J : Jacobian Y) (w : Forms J.A.alg) :
    pull J.A.addHom w = pull (SFT.fst _ _) w + pull (SFT.snd _ _) w
  bijective {Y : Curve} (J : Jacobian Y) : Function.Bijective J.forms
  admissible_iff {Y : Curve} (J : Jacobian Y) (w : Forms J.A.alg) :
    Y.Admissible (J.forms w) ↔
      ∀ B : AGp (Sp qbar), B.AbVar → 0 < B.dim →
      ∀ i : B ⟶ J.A, IsClosedImmersion i.alg.hom → pull i.alg w ≠ 0
  simple {Y : Curve} (h : Y.SimpleJacobian) {a : Y.Form} (ha : a ≠ 0) :
    Y.Admissible a

end Curve

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
