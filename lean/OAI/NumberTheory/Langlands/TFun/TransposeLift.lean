module

public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.MulFrame
public import OAI.NumberTheory.Langlands.ATBasic

/-! # Lifting monoidal structure through full faithfulness -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} [Tensor C] [Tensor D] [Tensor E]

def Traces (F : TFun D E) {X Y : D} {X' Y' : E}
    (i : IsoA (F X) X') (j : IsoA (F Y) Y') (f : Mor X Y) (g : Mor X' Y') : Prop :=
  F.atMor i j f = g

namespace Traces
variable {F : TFun D E} {X Y Z W : D} {X' Y' Z' W' : E}
  {i : IsoA (F X) X'} {j : IsoA (F Y) Y'} {k : IsoA (F Z) Z'} {l : IsoA (F W) W'}
  {f : Mor X Y} {g : Mor X' Y'} (h : F.Traces i j f g)
include h

theorem seq {f' : Mor Y Z} {g'} (h' : F.Traces j k f' g') :
    F.Traces i k (f ≫ₐ f') (g ≫ₐ g') := by
  unfold Traces at *
  rw [F.atMor_seq i j k, h, h']

theorem tensor {f' : Mor Z W} {g'} (h' : F.Traces k l f' g') :
    F.Traces (F.mulFrame i k) (F.mulFrame j l) (f ⊗ₐ f') (g ⊗ₐ g') := by
  unfold Traces at *
  rw [F.atMor_tMap, h, h']

theorem hom_eq : F.map f ≫ₐ j.hom = i.hom ≫ₐ g :=
  (F.atMor_eq_iff i j).mp h

theorem eq_of {f' g'} (faithful : F.Faithful)
    (h' : F.Traces i j f' g') (e : g = g') : f = f' :=
  faithful (j.hom_isIso.cancel_right.mp (by rw [h.hom_eq, h'.hom_eq, e]))

end Traces

namespace Lift

variable (F : TFun D E) (X : AF C D) (G : TFun C E)
  (full : F.Full) (faithful : F.Faithful) (i : AI (X.seq F.toAF) G.toAF)

def back {A B : D} {A' B' : E} (a : IsoA (F A) A') (b : IsoA (F B) B') (f : IsoA A' B') :
    IsoA A B := full.preimageIso faithful (a.trans (f.trans b.symm))

theorem tr_back {A B : D} {A' B' : E} (a : IsoA (F A) A') (b : IsoA (F B) B') (f : IsoA A' B') :
    F.Traces a b (back F full faithful a b f).hom f.hom := by
  unfold Traces
  rw [F.atMor_eq_iff]
  have k := full.map_preimage (a.trans (f.trans b.symm)).hom
  unfold back AF.Full.preimageIso
  simp only [k]
  simp

def monoidal : X.Monoidal := by
  have tid (A : C) : F.Traces (i.app A) (i.app A) (aid _) (aid _) := F.atMor_aid _
  have tm {A B : C} (f : Mor A B) :
      F.Traces (i.app A) (i.app B) (X.map f) (G.map f) :=
    (F.atMor_eq_iff ..).mpr (i.natural f)
  have tb := fun (A B : C) => tr_back F full faithful (F.mulFrame (i.app A) (i.app B))
    (i.app _) (G.mul A B)
  have tu := tr_back F full faithful F.unit.symm (i.app _) G.unit
  exact {
    mul A B := back F full faithful _ _ (G.mul A B)
    unit := back F full faithful _ _ G.unit
    mul_nat f g := (((tm f).tensor (tm g)).seq (tb _ _)).eq_of faithful
      ((tb _ _).seq (tm _)) (G.mul_nat f g)
    assoc A B Z := by
      refine Traces.eq_of ((((tb A B).tensor (tid Z)).seq
        ((tb _ _).seq (tm (tAssoc A B Z).hom)))) faithful
        (Traces.seq ?_ (((tid A).tensor (tb B Z)).seq (tb _ _))) (G.assoc A B Z)
      exact F.atMor_tAssoc ..
    braid A B := by
      refine ((tb A B).seq (tm (tBraid _ _).hom)).eq_of faithful
        (Traces.seq ?_ (tb _ _)) (G.braid A B)
      exact F.atMor_tBraid ..
    lunit A := ((tu.tensor (tid A)).seq ((tb _ A).seq (tm (tLUnit _).hom))).eq_of faithful
      (F.atMor_tLUnit _) (G.lunit A)
    runit A := (((tid A).tensor tu).seq ((tb A _).seq (tm (tRUnit _).hom))).eq_of faithful
      (F.atMor_tRUnit _) (G.runit A)
  }

def iso : TI ((monoidal F X G full faithful i).promote.seq F) G where
  toAI := i
  mul A B := by
    have h := (tr_back F full faithful (F.mulFrame (i.app A) (i.app B))
      (i.app _) (G.mul A B)).hom_eq
    rw [STFun.mulFrame_hom] at h
    change ((F.mul (X A) (X B)).hom ≫ₐ F.map _) ≫ₐ _ = _
    rw [Mor.seq_assoc]
    erw [h]
    simp
  unit := by
    have h := (tr_back F full faithful F.unit.symm (i.app _) G.unit).hom_eq
    change (F.unit.hom ≫ₐ F.map _) ≫ₐ _ = _
    rw [Mor.seq_assoc]
    erw [h]
    simp

end Lift
end OAI.NumberTheory.Langlands.TFun
