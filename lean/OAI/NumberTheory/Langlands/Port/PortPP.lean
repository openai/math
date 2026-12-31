module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
public import OAI.NumberTheory.Langlands.TensorPP.ArrayPortPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor

/-! # Port action on arithmetic array PP -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Packet

variable {R : Arith} {X Y Z : R.Bundle}
open Arith.Bundle

/-- Passive extension on generic cuts in array shape. -/
def arrayPP (p : Port X.inB Y.inB) : (Arith.Bundle.arrayPP X).Hom (Arith.Bundle.arrayPP Y) :=
  R.genTensor.arrayPort (arrays X) (arrays Y) p

variable {a : Mat}

theorem arrayPP_apply (p : Port X.inB Y.inB) (x : (Arith.Bundle.arrayPP X).pred a) :
    p.arrayPP x = R.genTensor.port (Mat.liftPort (arrays X) (arrays Y) p a) x := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem arrayPP_one (p : Port X.inB Y.inB) (x : (Arith.Bundle.arrayPP X).pred Mat.one) :
    p.arrayPP x = R.genTensor.port p x := by
  rewrite [arrayPP_apply, Mat.liftPort_one]
  rfl

@[simp] theorem arrayPP_refl (x : (Arith.Bundle.arrayPP X).pred a) :
    (Port.refl X.inB).arrayPP x = x := by
  have hr := Mat.liftPort_refl (arrays X) a
  change Mat.liftPort X.arrays X.arrays (Port.refl X.inB) _ = _ at hr
  rewrite [arrayPP_apply, hr]
  exact R.genTensor.port_refl (X := arrays X a) x

theorem arrayPP_trans (p : Port X.inB Y.inB) (q : Port Y.inB Z.inB) (x : (Arith.Bundle.arrayPP X).pred a) :
    (p.trans q).arrayPP x = q.arrayPP (p.arrayPP x) := by
  exact (congrArg (fun r => R.genTensor.port r x)
    (Mat.liftPort_trans X.arrays Y.arrays Z.arrays p q a)).trans
      (R.genTensor.port_trans ..)

end OAI.NumberTheory.Langlands.Port
