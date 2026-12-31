module
public import OAI.NumberTheory.Langlands.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-! # Viewing a roll through test curtain -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open _root_.CategoryTheory DG

variable {ι : Type} (T : Test ι) (C : DGCat.{0})
/-- Diagonal move after observation. Give this expression its own
name so alternate views with the same objects can be compared without
expensive reduction through dg mapping complexes. -/
@[expose] def doubleStep
    {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    (F : A ⥤ B ⥤ D) {x y : A} (e : x ⟶ y) {a b : B} (f : a ⟶ b) :
    (F.obj x).obj a ⟶ (F.obj y).obj b :=
  (F.map e).app a ≫ (F.obj y).map f

private theorem doubleStep_heq
    {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]
    (F G : A ⥤ B ⥤ D) (h : F = G) {x y : A} (e : x ⟶ y) {a b : B} (f : a ⟶ b) :
    doubleStep F e f ≍ doubleStep G e f := by subst G; exact .refl _

theorem watch {x y : (T.Rep C).Obj} (e : x ⟶ y) {a b : T.Packet} (f : a ⟶ b) :
    doubleStep (T.curtain.view C) e f = doubleStep (T.observe C) e f :=
  eq_of_heq (doubleStep_heq _ _ (T.curtain_view C) e f)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
