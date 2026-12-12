module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.HomologyBase
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen.Holonomy

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Analytic
open scoped TensorProduct

attribute [local irreducible] DiffSpace.sections

/-- `Curve` dictionary. -/
structure Dictionary : Prop where
  iff (X : SchFT qbar) :
    MixedTate.IsCompactCurve X ↔
      Smooth X.π ∧ IsProjective X.π ∧ ConnectedSpace X.X ∧ (∀ x, X.π.rdim x = 1)
  geom (X : SchFT qbar) : ConnectedSpace X.X ↔ GeometricallyConnected X.π
  compact (Y : Curve) : CompactSpace Y.C
  hausdorff (Y : Curve) : T2Space Y.C
  infinite (Y : Curve) : Infinite Y.P
  finite_forms (Y : Curve) : Module.Finite qbar Y.Form

/-- Period and form dictionary. -/
structure PeriodDictionary.{u} : Prop where
  singleton (Y : Curve) (R : Type) [CommRing R] [Algebra R ℂ] (a : Y.Form) {x : Y.C}
    (p : Curves.πpath x x) : Y.per R a (hur R p) = Y.IC p [a]
  admissible (Y : Curve) (a : Y.Form) {ι : Type u} (b : Module.Basis ι ℚ (Y.H ℚ)) :
    Y.Admissible a ↔ LinearIndependent ℚ (fun i => Y.per ℚ a (b i))
  rank (Y : Curve) (R : Type) [CommRing R] [Nontrivial R] :
    Module.Finite R (Y.H R) ∧ Module.Free R (Y.H R) ∧ Module.finrank R (Y.H R) = 2 * Y.genus
  hur_eq_zero (Y : Curve) (R : Type) [CommRing R] [CharZero R] {x : Y.C} (p : Curves.πpath x x) :
    hur R p = 0 ↔ hur ℤ p = 0
  hBase (Y : Curve) (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    IsBaseChange S (Y.hBase R S)
  hol (Y : Curve) : ∃ e : ℂ ⊗[qbar] Y.Form ≃ₗ[ℂ] Curves.OneForm Y.C,
    ∀ a, e ((1 : ℂ) ⊗ₜ a) = Y.holForm a
  injective (Y : Curve) : Function.Injective Y.holForm
  linearIndependent (Y : Curve) {ι : Type u} (a : ι → Y.Form) :
    LinearIndependent ℂ (Y.holForm ∘ a) ↔ LinearIndependent qbar a
  finrank_span (Y : Curve) {ι : Type u} (a : ι → Y.Form) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (Y.holForm ∘ a))) =
      Module.finrank qbar (Submodule.span qbar (Set.range a))
  proportional (Y : Curve) (a b : Y.Form) :
    (∃ c : ℂ, Y.holForm b = c • Y.holForm a) ↔ (∃ c : qbar, b = c • a)

/-- Surface dictionary. -/
structure SurfaceDictionary : Prop where
  nonconstant {X Y : Curve} (f : X.X ⟶ Y.X) :
    Nonconstant f ↔ ∃ x x' : X.C, f.pt x ≠ f.pt x'
  branched {X Y : Curve} {f : X.C → Y.C} :
    (∀ x, HolAt f x) → (∃ x x', f x ≠ f x') → Branched f
  degree_const {X Y : Curve} (y : Y.C) :
    degree (fun _ : X.C => y) = 0
  generic {X Y : Curve} (f : X.X ⟶ Y.X) :
    ∀ᶠ y : Y.P in Filter.cofinite, (f.pt ⁻¹' {y}).Finite ∧ (f.pt ⁻¹' {y}).ncard = degree f.pt
  of_iso {X Y : Curve} (e : X.X ≅ Y.X) :
    Function.Bijective (e.hom.pt : X.C → Y.C)
  iso {X Y : Curve} (hg : 2 ≤ Y.genus) {f : X.C → Y.C} :
    (∀ x, HolAt f x) → Function.Bijective f → ∃! e : X.X ≅ Y.X, e.hom.pt = f
  hyper (Y : Curve) (hg : 2 ≤ Y.genus) :
    Y.Hyper ↔ ∃ f : Y.X ⟶ P1.curve.X, degree f.pt = 2
  deck (Y : Curve) (hg : 2 ≤ Y.genus) (f : Y.C → P1.curve.C) :
    (∀ x, HolAt f x) → degree f = 2 →
    Y.Hyper ∧
    (∀ x y, f x = f y ↔ y = x ∨ y = Y.iota.hom.pt x) ∧
    (∀ x, mult f x ≠ 1 ↔ Y.iota.hom.pt x = x)
  iota (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    Y.iota.hom ≫ Y.iota.hom = 𝟙 _ ∧ Y.iota.hom ≠ 𝟙 _
  card (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) :
    {x | Y.mate x = x}.ncard = 2*Y.genus + 2
  algebraic (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) (x : Y.C) :
    Y.iota.hom.pt x = x → x ∈ Set.range Y.atC
  weier (Y : Curve) (hg : 2 ≤ Y.genus) (h : Y.Hyper) (x : Y.C) (p : P1.curve.C) :
    Y.iota.hom.pt x = x ↔
    ∃ f : Y.C → P1.curve.C, (∀ z, HolAt f z) ∧
      (∃ u v, f u ≠ f v) ∧ mult f x ≤ Y.genus ∧ ∀ z, (f z = p ↔ z = x)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
