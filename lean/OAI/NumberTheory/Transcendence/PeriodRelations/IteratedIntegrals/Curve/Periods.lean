module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period
public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Geo Betti Cell

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Cell.coh Cell.cohNat

variable (Y : Curve)

local notation "ι" => algebraMap qbar ℂ

/-- All forms are closed. -/
lemma form_cycle (ω : Y.Form) : ((NΓ qbar).obj (.op Y.X)).Cycle (i := 1) ω := by
  have := NΓ_subsingleton_high Y.X (i := 1 + 1)
    (fun x => by rw [Y.good.dim]; decide)
  exact Subsingleton.elim ..

/-- Class in cohomology of global differential forms. -/
def formCl : Y.Form →ₗ[qbar] ((NΓ qbar).obj (.op Y.X)).H 1 where
  toFun := ((NΓ qbar).obj (.op Y.X)).cl
  map_add' := fun _ _ => Cx.cl_add (Y.form_cycle _) (Y.form_cycle _)
  map_smul' := fun _ _ => Cx.cl_smul _ (Y.form_cycle _)

/-- Class in algebraic de Rham cohomology. -/
def formD : Y.Form →ₗ[qbar] (single Y.X).HD 1 :=
  (Y.X.formsD 1).comp Y.formCl

/-- Betti class. -/
def formB : Y.Form →ₛₗ[ι] cohom ℂ Y.C 1 :=
  (singleB MixedTate.qfiber ℂ 1 Y.X).toLinearMap.comp
    (((single Y.X).period ι 1).comp Y.formD)

/-- C-linear retyping of the Kronecker pairing. -/
def evalHC (R : Type) [CommRing R] [Algebra R ℂ] :
    cohom ℂ Y.C 1 →ₗ[ℂ] (Y.H R →ₗ[R] ℂ) where
  toFun := (frame _).evalH R (add_neg_cancel 1)
  map_add' := map_add _
  map_smul' z u :=
    LinearMap.ext fun x => (frame Y.C).pairH_smul_left
      (AddMonoidHom.smul.flip : ℂ →+ R →+ ℂ)
      (fun s a b => smul_comm b s a)
      (add_neg_cancel 1) z u x

/-- Ordinary periods. -/
def per (R : Type) [CommRing R] [Algebra R ℂ] :
    Y.Form →ₛₗ[ι] (Y.H R →ₗ[R] ℂ) :=
  (Y.evalHC R).comp Y.formB

/-- Admissibility: rational homology injects by pairing with this form. -/
def Admissible (ω : Y.Form) : Prop :=
  Function.Injective (Y.per ℚ ω)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
