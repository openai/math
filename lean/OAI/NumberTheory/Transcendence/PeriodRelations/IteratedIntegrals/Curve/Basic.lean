module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Betti.Chain
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

/-- A smooth projective connected curve over the algebraic numbers. -/
structure Curve where
  X : SchFT qbar
  good : MixedTate.IsCompactCurve X

namespace Curve

variable (Y : Curve)

/-- Complex points. -/
abbrev C := Y.X.pt MixedTate.qfiber
/-- Algebraic points. -/
abbrev P := Y.X.ratPt
/-- From algebraic to complex points. -/
abbrev atC : Y.P → Y.C := Y.X.ratMap MixedTate.qfiber

lemma atC_injective : Function.Injective Y.atC := Y.X.ratMap_injective _

/-- Singular first homology. -/
abbrev H (R : Type) [AddCommGroup R] : Type := Betti.homology R Y.C 1

instance : Smooth Y.X.π := Y.good.smooth
instance : IsProjective Y.X.π := Y.good.projective
instance : PathConnectedSpace Y.C := Y.good.conn

/-- Paths up to homotopy rel endpoints. -/
abbrev Path (x y : Y.P) := _root_.Path.Homotopic.Quotient (Y.atC x) (Y.atC y)

/-- Distinct endpoints, or a noncontractible loop. -/
def Nonidentity {x y : Y.P} (γ : Y.Path x y) : Prop :=
  ∀ _ : x = y, ¬ HEq γ (_root_.Path.Homotopic.Quotient.refl (Y.atC x))

lemma nonidentity_distinct {x y : Y.P} (γ : Y.Path x y) (h : x ≠ y) : Y.Nonidentity γ :=
  fun e => (h e).elim

@[simp] lemma nonidentity_loop {x : Y.P} (γ : Y.Path x x) :
    Y.Nonidentity γ ↔ γ ≠ _root_.Path.Homotopic.Quotient.refl _ := by
  simp [Nonidentity]

attribute [local irreducible] DiffSpace.sections

/-- The space of algebraic regular differentials. -/
def Form : Type := ((Geo.NΓ qbar).obj (.op Y.X)).E 1

instance : AddCommGroup Y.Form := by unfold Form; infer_instance
instance : Module qbar Y.Form :=
  (Cx.Scalar.inst (R := qbar) (X := (Geo.NΓ qbar).obj (.op Y.X)) 1)

/-- Genus: dimension of holomorphic differentials. -/
def genus : ℕ := Module.finrank qbar Y.Form

/-- Pullback. -/
def formPull {Y Z : Curve} (f : Y.X ⟶ Z.X) : Z.Form →ₗ[qbar] Y.Form :=
  ((Geo.NΓ qbar).map f.op).fLinear (Cx.ScalarF.linear (R := qbar) f.op) 1

/-- Has an automorphism acting as −1 on forms (a criterion for
hyperellipticity in genus at least two, the usage here). -/
def Hyper : Prop :=
  ∃ f : Y.X ≅ Y.X, ∀ ω : Y.Form, formPull f.hom ω = -ω

open Classical in
/-- Hyperelliptic involution; identity when absent. -/
def iota : Y.X ≅ Y.X := if h : Y.Hyper then h.choose else .refl _

lemma formPull_iota (h : Y.Hyper) (ω : Y.Form) :
    formPull Y.iota.hom ω = -ω := by
  rw [iota, dite_eq_left h]
  exact h.choose_spec ω

lemma iota_of_not_hyper (h : ¬Y.Hyper) :
    Y.iota = .refl _ := by rw [iota, dite_eq_right h]

/-- Image of a point by iota. -/
def mate (x : Y.P) : Y.P := Y.iota.hom.pt x

end Curve

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
