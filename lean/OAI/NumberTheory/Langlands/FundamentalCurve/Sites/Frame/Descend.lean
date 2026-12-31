module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame

open Display Context CategoryTheory

variable {k Z : Type} [CommRing k] [Group Z]
variable (F : Frame k Z) {c : Context Z} (I : (F.P.obj c).Eqn)

/-- Evaluation respects the tube equivalence. -/
def Descends : Prop :=
  ∀ X s t, F.Agree true X s t → I.on (F.evalObj X s) = I.on (F.evalObj X t)

/-- Descent of an equation to a stage of Y or of the separated curve.
Returns ⊤ if evaluation is not stable on that site. -/
def descend (sep : Bool) : (F.stage sep c).Eqn :=
  match sep with
  | false => I.restrict (F.eval c)
  | true => Eqn.make fun X => I.on (F.evalObj (F.under X) (F.label X))

theorem descend_false : F.descend I false = I.restrict (F.eval c) := rfl

theorem descend_on (h : F.Descends I) (sep) (X) :
    (F.descend I sep).on X = I.on (F.evalObj (F.under X) (F.label X)) := by
  cases sep
  · rfl
  apply Eqn.make_on
  intro X Y f
  exact (F.evalObj_map I (F.forget f) rfl).trans (h _ _ _ (F.agrees f)).symm

theorem descend_quot (h : F.Descends I) :
    (F.descend I true).restrict (F.quot c) = F.descend I false :=
  Eqn.ext fun _ => F.descend_on I h true _

variable {P : Type} [TopologicalSpace P] (M : Marks P (F.P.obj c))

/-- Descended orders. -/
def marking (sep : Bool) : Marks P (F.stage sep c) where
  ord b := F.descend (M.ord b) sep

theorem marking_false : F.marking M false = M.restrict (F.eval c) := rfl

theorem marking_ord (sep) (b) :
    (F.marking M sep).ord b = F.descend (M.ord b) sep := rfl

theorem marking_quot (h : ∀ b, F.Descends (M.ord b)) :
    (F.marking M true).restrict (F.quot c) = F.marking M false :=
  Marks.ext fun _ => F.descend_quot _ (h _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame
