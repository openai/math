module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Algebraic condition on vanishing of infinitesimal variation

For a line family, if all differentials of the period flags vanish,
each coherent cohomology class of p-forms on the fiber lifts to
the forms of the absolute total space, restricted to the fiber.
Here we define `LiftsForms`, the target condition. Forms come from
the de Rham complex (trivial log structures).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

variable {S : Scheme.{0}} {Y X : SFT S}

/-- The de Rham sheaf of p-forms. -/
abbrev forms (X : SFT S) (p : ℤ) : ModSh X.X.𝒪 :=
  ((LogFam.ofSFT S).obj X).diff.piece p

/-- Natural map to forms of a scheme over X. -/
def formsMap (i : Y ⟶ X) (p : ℤ) : ModSh.Map i.hom.map𝒪 (forms X p) (forms Y p) :=
  (LogFam.Map.allows ((LogFam.ofSFT S).map i)).pieceMap p

/-- Restricted forms to intrinsic forms. -/
def restrict (i : Y ⟶ X) (p : ℤ) :
    (i.hom.map𝒪.pullMod (forms X p)).Hom (forms Y p) :=
  (formsMap i p).fromPull

/-- Surjectivity for cohomology of forms on Y. -/
def LiftsForms (n : ℤ) (i : Y ⟶ X) : Prop :=
  ∀ p : ℤ, Function.Surjective ((restrict i p).ab.H (n - p))

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
