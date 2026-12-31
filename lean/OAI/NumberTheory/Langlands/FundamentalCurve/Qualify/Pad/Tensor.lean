module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tensoring pads
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B : R.Bundle} (p : Pad A B)

def iso : IsoA (p.carrier.gen ⊗ₒ A.gen) B.gen :=
  (p.carrier.tensor A).mapIso B p.e

theorem formula (X : A.Cut) :
    p.pad X = p.iso.hom.push ((tLeft p.carrier.gen).sub X) := rfl

theorem extend_iso (C : R.Bundle) :
    (p.extend C).iso.hom =
      (tAssoc p.carrier.gen A.gen C.gen).inv ≫ₐ p.iso.hom ▷ₐ C.gen := by
  change (p.carrier.tensor (A.tensor C)).map (B.tensor C)
    ((tAssoc _ _ _).inv ≫ₐ p.e.hom ▷ₐ C.obj) = _
  rw [Bundle.map_seq _ ((p.carrier.tensor A).tensor C),
    Bundle.map_tAssoc_inv, Bundle.map_tensor, Bundle.map_aid]
  rfl

theorem top : p.pad ⊤ = ⊤ := by
  rw [p.formula, AF.sub_top, Mor.push_top]
  exact p.iso.hom_epic.range

variable (C : R.Bundle)

theorem tensor (X : A.Cut) (Y : C.Cut) :
    (p.extend C).pad (X.tensor Y) = (p.pad X).tensor Y := by
  erw [formula, extend_iso, ← Sb.top_tensor, ← Sb.assoc_push_tensor,
    ← Mor.seq_push, IsoA.hom_inv_seq, Sb.push_tensor, Mor.aid_push, Sb.top_tensor]
  rfl

theorem coeff (X : A.Cut) :
    (p.extend C).pad ((tRight C.gen).sub X) = (tRight C.gen).sub (p.pad X) := by
  rw [← Sb.tensor_top, tensor, Sb.tensor_top]

theorem tail (Y : C.Cut) :
    (p.extend C).pad ((tLeft A.gen).sub Y) = (tLeft B.gen).sub Y := by
  rw [← Sb.top_tensor, tensor, p.top, Sb.top_tensor]

variable [R.NeutralTensor] (Z A : R.N)

theorem left_pad (X : (R.ofN A).Cut) :
    (left Z A).pad X = (tLeft (R.ofN Z).gen).sub X := by
  change (((R.ofN Z).tensor (R.ofN A)).map ((R.ofN Z).tensor (R.ofN A)) (aid _)).push
    ((tLeft (R.ofN Z).gen).sub X) = _
  rw [Bundle.map_aid, Mor.aid_push]

theorem right_pad (X : (R.ofN A).Cut) :
    (right A Z).pad X = (tRight (R.ofN Z).gen).sub X := by
  change (((R.ofN Z).tensor (R.ofN A)).map ((R.ofN A).tensor (R.ofN Z))
      (tBraid _ _).hom).push ((tLeft (R.ofN Z).gen).sub X) = _
  rw [Bundle.map_tBraid_hom, ← Sb.top_tensor, Sb.braid_push_tensor, Sb.tensor_top]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
