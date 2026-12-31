module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI
public import OAI.NumberTheory.Langlands.Search.LocalCompartmentPlus.LocalPlus
public import OAI.NumberTheory.Langlands.LMS.Stage.Cylinders
public import OAI.NumberTheory.Langlands.LMS.AtlasPack
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
public import OAI.NumberTheory.Langlands.LocalState

/-!
# Posting a loom row to a grade block

Base calculation for producing dawn data. See CalcClosure.
Independent of the choice of passive register and builder. All systems
and rooms here may then be viewed in arrow saturation (the relevant
data are definitionally equal).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom

open Geometry.Langlands

open Arrows EN Search

variable {V : Type} {n : V → ℝ}

abbrev dest (L : Loom n) (p : LiftPack L.world n) (X : plan.rows) :=
  p.reg.row (plan.label X).lab

section

variable [EmAtlasTheorem] [AtlasTheorem] (L : Loom n)

def postScale (X : plan.rows) (Λ : ℝ) : ℝ :=
  (Real.sqrt (len L.ar.G (L.ar.gen X)) * Λ)⁻¹

theorem postScale_pos (X : plan.rows) {Λ : ℝ} (hΛ : 0 < Λ)
    (hX : 0 < len L.ar.G (L.ar.gen X)) : 0 < L.postScale X Λ :=
  inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr hX) hΛ)

variable [LMS.AtlasTheory] (p : LiftPack L.world n) (X : plan.rows)
  {Λ : ℝ} {S : LMS.Stage p.C n} (r : p.S.Ruler (L.postScale X Λ) S)

local notation "A" => L.dest p X
local notation "B" => Row.block A rfl
local notation "U" => S.table (Row.grade A)

variable (v : V) (Q : L.ar.Room L.stationary v X)
  (Q' : (S.table (L.dest p X).grade).ar.Room (S.table _).stationary v
    ((L.dest p X).block rfl))

def postLocal (x : Q) : Q' :=
  (S.link _).asRoom ((A).blockFrame rfl) Q'
    (r.loc v ((p.L.loc v).map ((L.windows v).localState Q x)))

theorem postLocal_read (e : Em (L.world.loc v) (plan.label X)) :
    L.postLocal p X r v Q Q' ((L.windows v).readLocal Q e) =
      (S.link _).asRoom ((A).blockFrame rfl) Q'
        (r.loc v ((p.L.loc v).map e.state)) := by
  rw [postLocal, Scene.Windows.localState_readLocal]

abbrev Posted : Prop :=
  ∃ H, BasicCompartment Λ (L.ar.degree X) ((U).ar.degree B) H ∧
    ∀ v (Q : L.ar.Room L.stationary v X) (Q' : (U).ar.Room (U).stationary v B),
      LocalCompartmentPlus Λ (L.ar.degree X) ((U).ar.degree B) H
        (n v) (AR.Room.prism Q) (AR.Room.prism Q') (L.postLocal p X r v Q Q')

end

class Calc : Prop where
  post {V : Type} {n : V → ℝ}
    [EmAtlasTheorem] [AtlasTheorem] [LMS.AtlasTheory] [RecognitionAPI.{0}]
    (L : Loom n) (p : LiftPack L.world n) (X : plan.rows) {Λ : ℝ}
    {S : LMS.Stage p.C n} (r : p.S.Ruler (L.postScale X Λ) S)
    (hΛ : 0 < Λ) (hX : 0 < len L.ar.G (L.ar.gen X)) :
    L.Posted p X r

alias post := Calc.post

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
