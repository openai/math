module

public import OAI.NumberTheory.Langlands.TFun.TransposeLift
public import OAI.NumberTheory.Langlands.FunctorStrict
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.EquivBasic

/-! # Inverse of tensor equivalence -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TFun
open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} [Tensor C] [Tensor D] [Tensor E]
  (F : TFun C D)

def preimageTI {G H : TFun E C} (full : F.Full) (faithful : F.Faithful)
    (i : TI (G.seq F) (H.seq F)) : TI G H := by
  let s := full.preimageAI (P := G.toAF) (Q := H.toAF) faithful i.toAI
  have k X : F.map (s.app X).hom = (i.app X).hom := full.map_preimage _
  refine { s with mul := ?_, unit := ?_ }
  · intro X Y
    apply faithful
    apply (F.mul _ _).hom_isIso.cancel_left.mp
    rw [AF.map_seq, AF.map_seq, k, ← Mor.seq_assoc, ← Mor.seq_assoc _ (F.map (_ ⊗ₐ _)),
      ← F.mul_nat, k, k, Mor.seq_assoc (_ ⊗ₐ _)]
    exact i.mul X Y
  · apply faithful
    apply F.unit.hom_isIso.cancel_left.mp
    rw [AF.map_seq, k, ← Mor.seq_assoc]
    exact i.unit

variable (h : F.IsEquiv)

/-- Tensor inverse. -/
@[instance_reducible] def inverse : TFun D C :=
  (Lift.monoidal F h.equiv.inverse (.id D) h.full h.faithful h.equiv.counit).promote

def ε : TI ((F.inverse h).seq F) (.id D) :=
  Lift.iso F _ _ h.full h.faithful _

def η : TI (.id C) (F.seq (F.inverse h)) :=
  F.preimageTI h.full h.faithful
    (((F.ε h).symm.pre F).copyEnds (by simp [seq_id, id_seq]) (seq_assoc ..).symm)

theorem map_η (X : C) :
    F.map ((F.η h).app X).hom = ((F.ε h).app (F X)).inv :=
  h.full.map_preimage _

end OAI.NumberTheory.Langlands.TFun
