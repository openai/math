module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Draft.Run
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back
public import OAI.NumberTheory.Langlands.Low.Brew
public import OAI.NumberTheory.Langlands.Low.Flame.Light
import OAI.NumberTheory.Langlands.Low.Opposite

/-! # The stage of a passive system -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac WindowOp
open ArithmeticShtukas.Showroom

variable [Wires.ExtensionKit.{0,0}] {B : Cloud} [B.Central]
  (A : System B .standard) [LengthComplete A.C]

namespace System

@[instance_reducible] def stage : Stage B where
  C := A.C
  F := A.F
  door := A.light.door

lemma bright : A.stage.Bright where
  full := A.light.door_on
  replica := A.light.door_replica

lemma back : A.stage.Back := by
  refine ⟨A.light.op.door, ?_⟩
  intro d hd X u p
  change A.light.op.cut hd (X := X.op) u.op = p.op ↔ A.light.cut hd u = p
  rw [A.light.op_cut]
  exact Sb.op_inj

end System

variable [Serre.Available.{0}] [Brew]
  {I : Type} {U : UFrame I} {A}
  (H : Church U (fun _ => A)) [LengthComplete H.C]

namespace Church

def frame : Frame H.stage A.stage U (passT B U) where
  stitch := H.stitch
  onto := H.onto
  length p := by simpa only [Units.standard, div_one] using! H.stitch_len p
  top := H.stitch_top
  bot := H.stitch_bot
  sup := H.stitch_sup
  inf := H.stitch_inf
  push := H.stitch_push
  pull := H.stitch_pull
  up_push := H.stitch_up_push
  up_pull := H.stitch_up_pull
  down_push := H.stitch_down_push
  down_pull := H.stitch_down_pull
  rectangle _ p q := by
    refine Eq.trans ?_ (H.stitch_box p q)
    refine congrArg H.stitch (funext fun i => ?_)
    change (((eval A.stage.F _).map (aid _)).push _) = _
    rw [AF.map_aid, Mor.aid_push]
    rfl

def draft : Draft A.stage U H.stage where
  frame := H.frame
  pair hd _ p := (H.cut_stitch hd p).trans
    (congrArg _ (funext fun _ => (A.light.door_cut hd _).symm))

end Church
end OAI.NumberTheory.Langlands.Low
