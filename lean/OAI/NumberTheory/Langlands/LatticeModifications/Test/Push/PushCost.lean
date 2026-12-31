module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
import OAI.NumberTheory.Langlands.PriceCost

/-! Reading the cost of a mark on a representation against an
isomorphism back (a detector of scalar defect). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.Push

open _root_.CategoryTheory DG

variable {ι : Type} {S : Test ι}
    {C : DGCat.{0}} [Stable C] (P : Price C.triCat)
    [PushLaw]

lemma cost_right (m : S.Push) (X : (S.Rep C).Obj) (p : S.Packet)
    (η : m.move.f.obj p ⟶ p) (i : IsIso (S.gen.map η)) :
    P.cost ((S.atPacket C p).h.map ((m.mark C).arrow X)) =
      P.cost ((S.gen ⋙ X.h).map (m.s.app p ≫ η)) := by
  obtain ⟨k,h⟩ := m.recognizes C X
  have : IsIso ((S.gen ⋙ X.h).map η) := by
    change IsIso (X.h.map (S.gen.map η))
    infer_instance
  rw [Functor.map_comp, P.cost_comp_iso]
  let j : (S.atPacket C p).h.obj ((m.mark C).obj X) ≅
      (S.gen ⋙ X.h).obj (m.move.f.obj p) := k.app p
  exact (P.cost_comp_iso _ j.hom).symm.trans
    (congrArg (fun f : (S.atPacket C p).h.obj X ⟶ (S.gen ⋙ X.h).obj _ => P.cost f) (h p))

end OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
