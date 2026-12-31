module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Actual
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global

/-! # Local and partial global lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands
open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] [Points k]
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

/--
A proposed pairing input. Tensor entry via the forms; distinguished
domain of pairs (tensor, profile) with a proposed global lift there.
For convenience the D-component `emit` of the proposed lift is extended
linearly to all pairs; the value off the domain will not be used.
-/
structure Leaf (U : Setup D P) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  forms : V →ₗ[ℂ] Γₘ U.family.O
  domain : Submodule ℝ (PSquare ℝ V × P)
  emit : PSquare ℝ V × P →ₗ[ℝ] Γₘ U.ds

namespace Leaf
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (l : U.Leaf V)

/-- Forms on a test. -/
def formsAt (X) : V →ₗ[ℝ] (U.dec X).O :=
  U.family.atO (l.forms.restrictScalars ℝ) X

/-- Tensor entry. -/
def tensor : PSquare ℝ V →ₗ[ℝ] Γₘ U.ts :=
  U.family.pattern (l.forms.restrictScalars ℝ)

/-- Label map. -/
def label : PSquare ℝ V × P →ₗ[ℝ] U.ext.GL :=
  l.tensor.prodMap LinearMap.id

theorem label_apply (a) : l.label a = (l.tensor a.1, a.2) := rfl

/-- Tensor entry well-defined; all pairs lift locally; pairs in the domain
also lift globally. Both claimed with presentations on a covering chart. -/
structure Ready (X : D.Test) : Prop where
  patterns : U.family.HasPatterns (l.forms.restrictScalars ℝ)
  reaches (Y) : Nonempty (Y ⟶ X)
  localLift (t p) : ∃ d, U.ext.Presented ((l.tensor t).app X) p d
  presented {a} : a ∈ l.domain →
    U.ext.Presented ((l.tensor a.1).app X) a.2 ((l.emit a).app X)

/-- Unary-case recovery. -/
structure Unary : Prop where
  bijective : Function.Bijective l.forms
  small (x : ℕ → V) : U.family.GlobalSmall (fun i => l.forms (x i)) ↔
    Filter.Tendsto x Filter.atTop (nhds 0)

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  {U' : Setup D' P'} {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℂ V']

/-- Compatibility. -/
structure Transports (l' : U'.Leaf V') (c : U.Compare U' F φ) (g : V →L[ℝ] V') : Prop where
  forms (v) : c.mapping.gpull (l.forms v) = l'.forms (g v)
  domain {a} : a ∈ l.domain → (PSquare.map g a.1, φ a.2) ∈ l'.domain
  emit {a} : a ∈ l.domain →
    (decMor _ c.mapping).sections (l.emit a) = l'.emit (PSquare.map g a.1, φ a.2)

end Leaf
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
