module

public import OAI.NumberTheory.RankCircuits.Freeze.Bond
public import OAI.NumberTheory.EllipticRank.FineBooth.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St HX.Obj

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Course
variable (C : Course z)

def place := z.main.pilot hiSlot C.landing

theorem high_eq_brand : C.high = z.High.act C.place * C.brand := by
  rw [high,atSlot,packet,board,
    C.landing_pm.clearance.pilot_mul C.admits_base.belt (by trop),
    Arena.Obj.act_mul]; rfl

end Course

private theorem Oiled.move (i : (z.main.X hiSlot).Aut)
    (a : ∀ {X}, X.Fits gS →
       highCost z (i.move X) =ₐ[z.main.G.res gS.v] highCost z X)
    {x cost} (h : Oiled x cost) : Oiled (z.High.act i x) cost := by
  obtain ⟨X,y,p,b,f,d⟩ := h
  refine ⟨i.move X,z.High.act i y,?_,?_,?_,?_⟩
  · as_aux_lemma => exact p.act i
  · as_aux_lemma => exact b.move i
  · rtrop only [a p.fits,f]
  · rwa [Arena.Obj.Iso.d]

theorem Course.Marked.oiled {C : Course z} {x cost} (h : C.Marked x cost) :
    Oiled (C.high x) cost := by
  rw [C.high_eq_brand,Arena.Obj.Iso.mul_apply]
  exact Oiled.move C.place C.landing_cost h

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
