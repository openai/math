module

public import OAI.NumberTheory.RankCircuits.Freeze.Museum
public import OAI.NumberTheory.RankCircuits.Freeze.Turntable

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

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

private theorem roughFare {a} (r : Region z a) {c} {i : (z.main.X r.slot).Aut}
    (f : z.main.Freight r.slot i.hom c)
    (cheap : c ≤ Q 3100 * r.unit)
    (U) : (QS 3500).Mod (r.expense (i.image U) - r.expense U).val := by
  have k := r.expense_aut (f.sq z.vf (by trop) z.vf.ready_coat) U
  rtrop only [k,cheap,r.base_pin,r.unit_ok,r.base_pos,pin_f z]


private theorem fare (U) :
    (QS 3500).Mod ((z.hReg low0_low).expense (C.pilot.image U) - (z.hReg low0_low).expense U).val := by
  apply roughFare _ (C.admits_base.freight (s:=hiSlot) (by trop))
  change _ ≤ _ * hiSlot.mu
  trop only [C.cost_base,frost_high z]

theorem board_bond {X : (z.main.X hiSlot).Flag}
    (b : X.box amplitude) (m : gS.Mod (highCost z X).val) :
    gS.Mod (highCost z (C.pilot.move X)).val := by
  suffices k : gS.Mod (highCost z (C.pilot.move X) - highCost z X).val by rtrop only [m,k]
  change gS.Mod ((z.hReg low0_low).charge (C.pilot.move X) - (z.hReg low0_low).charge X).val
  rw [Region.charge_eq,Region.charge_eq]
  suffices k : (z.main.G.res ((Q 10000)⁻¹)) *
      ((C.pilot.move X).lift (z.hReg low0_low).expense - X.lift (z.hReg low0_low).expense) =ₐ[z.main.G.res (Q 5000)] 0 by
    have gen (x : z.main.G.R) (e : z.main.G.res ((Q 10000)⁻¹) * x =ₐ[z.main.G.res (Q 5000)] 0) :
        gS.Mod x.val := by rtrop only [e]
    exact gen _ k
  layer t
  simp only [Iso.cut_move, sub_sub_sub_cancel_right]
  rcases le_or_gt t (-amplitude) with d|d
  · left; rw [b.low d]; simp
  rcases le_or_gt t amplitude with u|u
  · right; exact ⟨by rtrop only [C.fare (X.cut t)],by rtrop only [u,d]⟩
  left; rw [b.high u]; simp

theorem booked {l : Low s} {x y} (e : (z.express l).Link x y) (b : Embark x) :
    ∃ c, (z.roofTube l).Ticket (C.high x) (C.insert s y) c := by
  obtain ⟨X,p,u,h⟩ := b
  have q := z.roof_image l (z.roof_of_express l e) p (by rtrop only [h])
  refine ⟨gS.res (highCost z (C.pilot.move X)),(z.roofTube_ticket l).mpr
    ⟨_,p.act C.pilot,C.clearance.outbound_projects l q,?_⟩⟩
  change (highCost z (C.pilot.move X)).val ≤ₐ[_] _
  rtrop only [C.board_bond u (by rtrop only [h])]

end Course

theorem booked_raw (l : Low s) {X : (z.main.X hiSlot).Flag} {x}
    (p : z.High.Projects X x) (m : gS.Mod (highCost z X).val) :
    ∃ y, (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) y ∧
      ∃ c, (z.roofTube l).Ticket x y c :=
  let q := (z.Pool s).projects_project _ (p.fits.map (z.main.poolHigh s hiSlot))
  ⟨_,q,gS.res (highCost z X),(z.roofTube_ticket l).mpr ⟨_,p,q,by rtrop only [m]⟩⟩

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
