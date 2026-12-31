module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reserves

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-- Under flat switching, transfer by a zigzag at same rank and label. -/
theorem pioneer [RoofLaw] (o : Reserves e)
    (b : e.Basic) (t : e.Turns True) (p q : e.Packet)
    (l : e.program.test.label p = e.program.test.label q)
    (r : e.program.test.rank p = e.program.test.rank q) :
    Relation.EqvGen (fun p q : e.Packet =>
      e.program.test.label p = e.program.test.label q ∧
      e.program.test.rank p = e.program.test.rank q ∧
      ∃ f : p ⟶ q, IsIso (e.program.test.gen.map f)) p q := by
  have g : Equates (Course.full e) True p q := by
    obtain ⟨s,h,d⟩ := o.fresh (e.program.test.label p) _ ((own p).join (own q))
    have a : (Course.full e).Basics True := Course.basics_full _
    obtain ⟨_,x,u,i⟩ := matched (p := p) a b t s (h.of (.left ..)) d
    obtain ⟨_,y,v,j⟩ := matched (p := q) a b t s (h.of (.right ..)) (d.trans l)
    exact i.trans ((Slot.of_rank a b x y (u.symm.trans (r.trans v))).trans j.symm)
  clear l r
  induction g with
  | rel _ _ h => exact .rel _ _ ⟨h.1 trivial, h.2⟩
  | refl => exact .refl _
  | symm _ _ _ i => exact .symm _ _ i
  | trans _ _ _ _ _ i j => exact .trans _ _ _ i j

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
