module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.KitRep.Library
public import OAI.NumberTheory.Langlands.ThermometerLift

/-!
# Thermal preparation

Given the neutral thermometer, compile a press into **one** arrow on
neutrals, from the input register to the output. This will serve as
`M.Prep D` after localization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open scoped Ac

variable {K : LabelKit}
variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]

namespace Dial

abbrev Reading (R : KitRep K C) (L : Lab K) := Meter (Sb (R.wire L)) ℝ

def plus (R : KitRep K C) {A B : Lab K} (m : Reading R A) (n : Reading R B) :
    Reading R (A.prod B) :=
  (m.tensorAdd n).via (R.mul ..)

def temp (R : KitRep K C) (T : Thermometer R) (L : Lab K) (s : ℝ) : Reading R L :=
  (T.m L).map (s * ·) (by fun_prop)

end Dial

namespace Press
open Dial

variable {ι : Type} [Fintype ι] {input : Lab K} {bank : Option ι → Lab K}
  (M : Press input bank) {R : KitRep K C} (T : Thermometer R)

/-- Target thermal reading. -/
def dial : Reading R M.out :=
  plus R (plus R
    (temp R T (Lab.pack bank) M.workCoeff)
    (temp R T M.pad M.padCoeff)) (.const _ 0)

/-- Preparation in neutral registers. One thermal slice, in new coordinates. -/
def fire : Mor (R.wire input) (R.wire M.out) :=
  (R.gate M.gate).hom ≫ₐ (M.dial T).proj M.keep

end Press

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D] [TensorMeasured D]
variable (F : TFun C D) (hs : F.toAF.Scales 1)

namespace Dial

lemma push_plus [LengthComplete C] (R : KitRep K C)
    {A B : Lab K} (m : Reading R A) (n : Reading R B) :
    (plus R m n).push (hs.rankHom _) =
      plus (R.seq F.core) (m.push (hs.rankHom _)) (n.push (hs.rankHom _)) := by
  rw [plus, Meter.push_via, Meter.push_tensorAdd F hs (Meter.boxJoint ..), ← Meter.via_trans]
  rfl

lemma push_temp (R : KitRep K C) (T : Thermometer R) (A : Lab K) (a : ℝ) :
    (temp R T A a).push (hs.rankHom _) =
      temp (R.seq F.core) (T.push F hs) A a := by
  rw [temp, Meter.push_map]
  rfl

end Dial

namespace Press
open Dial

variable [LengthComplete C]
variable {ι : Type} [Fintype ι] {input : Lab K} {bank : Option ι → Lab K}
  (M : Press input bank) {R : KitRep K C} (T : Thermometer R)

lemma push_dial :
    (M.dial T).push (hs.rankHom _) = M.dial (T.push F hs) := by
  rw [dial, push_plus, push_plus, push_temp, push_temp, Meter.push_const]
  rfl

lemma map_fire :
    F.toAF.map (M.fire T) = M.fire (T.push F hs) := by
  unfold fire
  rw [← push_dial, Meter.proj_push, AF.map_seq]
  rfl

end Press
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
