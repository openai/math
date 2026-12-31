module

public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Testing monoidality of natural transformations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {B C D E : Ac} [Tensor B] [Tensor C] [Tensor D] [Tensor E]
  (F G : TFun C D) (a : AT F.toAF G.toAF)

/-- Compatibility on one pair. -/
def MulTest (X Y : C) : Prop :=
  (F.mul X Y).hom ≫ₐ a.app _ = a.app X ⊗ₐ a.app Y ≫ₐ (G.mul X Y).hom

/-- Monoidality, as a proposition. -/
structure Respects : Prop where
  mul (X Y : C) : F.MulTest G a X Y
  unit : F.unit.hom ≫ₐ a.app (tUnit C) = G.unit.hom

variable {F G a} {X X' Y Y' : C}

theorem respects (a : TT F G) : F.Respects G a.toAT := ⟨a.mul, a.unit⟩

def Respects.tt (h : F.Respects G a) : TT F G := ⟨⟨a, h.mul⟩, h.unit⟩

def Respects.ti {a : AI F.toAF G.toAF} (h : F.Respects G a.hom) : TI F G :=
  ⟨⟨a, h.mul⟩, h.unit⟩

variable (F G a) in
private theorem mul_nat' (f : Mor X X') (g : Mor Y Y') :
    (F.map f ⊗ₐ F.map g) ≫ₐ a.app _ ⊗ₐ a.app _ ≫ₐ (G.mul _ _).hom =
      a.app _ ⊗ₐ a.app _ ≫ₐ (G.mul _ _).hom ≫ₐ G.map (f ⊗ₐ g) := by
  rw [← Mor.seq_assoc, tMap_seq_tMap, a.natural, a.natural, tMap_seq,
    Mor.seq_assoc, G.mul_nat]

variable [Abel D]

theorem MulTest.of_monic (f : Mor X X') (g : Mor Y Y') (hm : (G.map (f ⊗ₐ g)).Monic)
    (h : F.MulTest G a X' Y') : F.MulTest G a X Y := by
  unfold MulTest at *
  apply hm.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, ← mul_nat' F, ← h, raₐ% F.mul_nat, a.natural]

theorem MulTest.of_epic (f : Mor X X') (g : Mor Y Y') (he : (F.map (f ⊗ₐ g)).Epic)
    (h : F.MulTest G a X Y) : F.MulTest G a X' Y' := by
  have hep : ((F.map f ⊗ₐ F.map g) ≫ₐ (F.mul _ _).hom).Epic := by
    rw [F.mul_nat]
    exact (F.mul _ _).hom_epic.seq he
  have hep' : (F.map f ⊗ₐ F.map g).Epic := by
    simpa using hep.seq (F.mul _ _).inv_epic
  unfold MulTest at *
  apply hep'.cancel.mp
  rw [mul_nat', raₐ% F.mul_nat, a.natural, ← Mor.seq_assoc, h, Mor.seq_assoc]

theorem Respects.pre_mulTest (i : TFun B C)
    (h : (i.seq F).Respects (i.seq G) (a.pre i.toAF))
    (X Y : B) : F.MulTest G a (i X) (i Y) := by
  have e := h.mul X Y
  dsimp [MulTest] at e
  apply (G.iso (i.mul X Y)).hom_monic.cancel.mp
  simpa [a.natural] using e

theorem Respects.pre_unit (i : TFun B C)
    (h : (i.seq F).Respects (i.seq G) (a.pre i.toAF)) :
    F.unit.hom ≫ₐ a.app (tUnit C) = G.unit.hom := by
  apply (G.iso i.unit).hom_monic.cancel.mp
  simpa [a.natural] using h.unit


omit [Abel D] in
theorem Respects.post_mul [Abel E] (i : TFun D E)
    (h : (F.seq i).Respects (G.seq i) (a.post i.toAF)) (X Y : C) :
    i.map ((F.mul X Y).hom ≫ₐ a.app _) = i.map (a.app X ⊗ₐ a.app Y ≫ₐ (G.mul X Y).hom) := by
  apply (i.mul (F X) (F Y)).hom_epic.cancel.mp
  rw [AF.map_seq, AF.map_seq, ← raₐ% i.mul_nat]
  simpa [MulTest] using h.mul X Y

omit [Abel D] in
theorem Respects.post_unit [Abel E] (i : TFun D E)
    (h : (F.seq i).Respects (G.seq i) (a.post i.toAF)) :
    i.map (F.unit.hom ≫ₐ a.app _) = i.map G.unit.hom := by
  apply i.unit.hom_epic.cancel.mp
  simpa using h.unit

end OAI.NumberTheory.Langlands.TFun
