module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pins
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Alarm
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! Agreement lifts to bounded solutions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG

variable {R X Y C : DGCat.{0}} [Stable X] [Stable Y] [Stable C]
    {P : Price X.triCat} {Q : Price Y.triCat} {H : Price C.triCat} {j : Enh R X}
    {ι κ : Type} {U : Test ι} {V : Test κ}
    {a : Enh X (U.Rep C)} {b : Enh Y (V.Rep C)}
    {hot : V.Packet → Prop} {also : U.Packet → Prop}
    {M : Type} [RoofLaw] [Stable R]

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.post DGCat.instCategoryObj

theorem tune (h : Hearth P j)
    (hx : Aura P H a also) (hy : Aura Q H b hot) {q : V.Packet}
    {s : Nick M R (U.Rep Y)} {t : Nick M R X} (e : Chord a b q s t)
    {s' : Nick M X (U.Rep Y)} (bs : s'.Both (Pins P Q)) (us : s'.pre j ≅ s)
    {t' : Nick M X X} (bt : t'.Both (fun F => P.MapBounded P F.h)) (ut : t'.pre j ≅ t) :
    Chord a b q s' t' := by
  let v := (V.atPacket _ q).enh.comp b
  refine pins_reflect h hx.complete.direct ?_ ?_ ?_
  · have left (F : Enh X X) (g : P.MapBounded P F.h) : Pins P H (a.comp F) := by
      intro i
      rw [← DGCat.Obj.comp_assoc, DGCat.Obj.comp_h]
      exact g.trans (hx.vertex i)
    exact ⟨left t'.src bt.1, left t'.tgt bt.2⟩
  · have right (F : Enh X (U.Rep Y)) (g : Pins P Q F) : Pins P H ((v.post _).comp F) := by
      intro i
      rw [churn, DGCat.Obj.comp_h]
      exact (g i).trans (hy.vertex _)
    exact ⟨right s'.src bs.1, right s'.tgt bs.2⟩
  · rw [Nick.pre_post, Nick.pre_post]
    exact Nick.postIso ut _ ≪≫ Nonempty.some e ≪≫ Nick.postIso us.symm _

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
