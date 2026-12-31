module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Stage
public import OAI.NumberTheory.Langlands.LMS.Builder

/-!
# Loom posting to a passive tower

Assemble dawn data at a scale Λ, from a lifted loom into the rescaled stage
builder. Abstract in the choice of passive register.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom

open Geometry.Langlands

open Arrows EN LMS

variable {V Ω : Type} {n : V → ℝ}
  [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI] [RecognitionAPI.{0}]
  [AtlasTheory] [Scene.LiftTheorem] [AR.FillTheorem] [ColumnTheorem]
  [AR.SatAPI] [Calc]

variable (L : Loom n) (p : LiftPack L.world n) (X : plan.rows)
  {Λ : ℝ} {S : LMS.Stage p.C n} (r : p.S.Ruler (L.postScale X Λ) S)
  (hΛ : 0 < Λ) (hX : 0 < len L.ar.G (L.ar.gen X))
  {m : Rows.Grade p.C} {Y : Rows.block m}
  {reg : AR.Register (R := (S.table m).ar) Ω Y}
  (o : (S.builder (r.rect p.rect) (L.dest p X).grade reg).Output)

local notation "A" => L.dest p X
local notation "R" => Atlas.ar (S.table (Row.grade A))

@[implicit_reducible]
def dawn : Dawn.Stage L.rooms X Ω where
  ladder := o.ladder
  rooms := (o.ladder.R 0).rooms (o.ladder.clock 0)
  X := (R).fill ((A).block rfl)
  H := (L.post p X r hΛ hX).choose
  T v := L.postLocal p X r v (L.rooms v X) ((o.ladder.R 0).rooms
    (o.ladder.clock 0) v ((R).fill ((A).block rfl)))

local notation "D" => L.dawn p X r hΛ hX o

theorem valid_dawn : (D).Valid Λ (.canonical Ω reg.book.rate) where
  tower := o.good
  basic := (L.post p X r hΛ hX).choose_spec.1
  loc v := ((L.post p X r hΛ hX).choose_spec.2 v _ _).toLocalCompartment

theorem dawn_read (v : V) (e : Em (L.world.loc v) (plan.label X)) :
    (D).T v ((L.windows v).readLocal (L.rooms v X) e) =
      (S.link _).asRoom ((A).blockFrame rfl)
        (show (R).Room (S.table _).stationary v ((A).block rfl) from (D).hall v)
        (r.loc v ((p.L.loc v).map e.state)) :=
  L.postLocal_read p X r v (L.rooms v X) _ e

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
