module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Rack
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! Agreement shifted to enhancements. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG

variable {R X Y C : DGCat.{0}} {ι κ M : Type} {U : Test ι} {V : Test κ}

def Chord (a : Enh X (U.Rep C)) (b : Enh Y (V.Rep C)) (q : V.Packet)
    (s : Nick M R (U.Rep Y)) (t : Nick M R X) : Prop :=
  Nonempty (t.post a ≅ s.post (((V.atPacket _ q).enh.comp b).post _))

lemma chord_rep (a : X ⟶ U.Rep C) (b : Y ⟶ V.Rep C) (q : V.Packet)
    (s : Nick M R (U.Rep Y)) (t : Nick M R X) :
    Chord a.rep b.rep q s t ↔
      Nonempty (t.post a.rep ≅ s.post ((b ≫ (V.atPacket _ q).arr).rep.post _)) := by
  let v := V.atPacket C q
  let e : (b ≫ v.arr).rep ≅ v.enh.comp b.rep :=
    DMap.repComp _ _ ≪≫ (b.rep.pre C).h.mapIso (DMap.mkRepIso _)
  let i := s.postChange ((postFunctor U.T.bar Y C).h.mapIso e)
  exact ⟨Nonempty.map (· ≪≫ i.symm), Nonempty.map (· ≪≫ i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
