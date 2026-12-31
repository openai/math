module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stroke
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
public import OAI.NumberTheory.Langlands.TensorPP.Triple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Strokes on cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid] {X : B.R.N}

open Arith OrderDual

variable {c : Backdrop T} {j : Bool} {w : NNReal}
  {x : (duo T).pred (A.tapeWire w ⊗ₒ X)} {u : (c.seat A).Ecut (B.R.ofN X) w}

theorem Stroke.iso (h : Stroke c j w x u) {Y : B.R.N} (e : IsoA X Y) :
    Stroke c j w ((duo T).map (A.tapeWire w ◁ₐ e.hom) x)
      ((c.seat A).isoCut _ _ (B.R.nGen.iso e) w u) := by
  rcases h with ⟨d,rfl,rfl⟩
  rw [← (T.axis j).app_map]
  refine ⟨_,rfl,?_⟩
  let Z := B.R.ofN (A.tapeWire w)
  have q : B.R.nGen.map (A.tapeWire w ◁ₐ e.hom) =
      Z.gen ◁ₐ (B.R.nGen.iso e).hom := by
    change Bundle.map (Z.tensor (B.R.ofN X)) (Z.tensor (B.R.ofN Y))
      (Z.obj ◁ₐ B.R.nObj.map e.hom) = _
    rw [Bundle.map_tensor,Bundle.map_aid]
    rfl
  exact congrArg (fun f => toDual (Mor.push f d.val)) q.symm

theorem Stroke.cyl (h : Stroke c j w x u) (Y : B.R.N) :
    Stroke c j w ((duo T).ten.cyl12 Y x)
      ((c.seat A).cylCut _ (B.R.ofN Y) w u) := by
  rcases h with ⟨d,rfl,rfl⟩
  rw [TensorPP.cyl12, ← (T.axis j).app_cyl, ← (T.axis j).app_map]
  refine ⟨_,rfl,?_⟩
  let Z := B.R.ofN (A.tapeWire w)
  let f := (tAssoc (A.tapeWire w) X Y).hom
  have q : B.R.nGen.map f = (tAssoc Z.gen (B.R.ofN X).gen (B.R.ofN Y).gen).hom :=
    Bundle.map_tAssoc_hom Z _ _
  have k := congrArg₂ (fun g a => toDual (Mor.push g a)) q (val_cyl d Y)
  exact k.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
