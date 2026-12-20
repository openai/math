/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Rails

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Igneous Square HX VF Tunnel ScaleSeq
set_option synthInstance.maxSize 4096
variable [PlaceAPI] [Rails]
variable (z : Archive) {s : Slot}

variable (l : Low s)

theorem roofTube_ticket {x y c} :
    (z.roofTube l).Ticket x y c ↔
    ∃ X, z.High.Projects X x ∧
      (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) y ∧
      (highCost z X).val ≤ₐ[gS.v] c.val := by
  change (z.hReg l).bar.Ticket x y c ↔ _
  simp only [Bar.Ticket,VF.Region.bar_charge]
  rfl

theorem localTube_ticket {x y c} :
    (z.localTube l).Ticket x y c ↔
    ∃ X, (z.stageView s).Projects X x ∧
      (z.Pool s).Projects ((z.main.poolLow s hiSlot).map X) y ∧
      (lowCost z s X).val ≤ₐ[gS.v] c.val := by
  change (z.lReg l).bar.Ticket x y c ↔ _
  simp only [Bar.Ticket,VF.Region.bar_charge]
  rfl

theorem highCost_floor {X} (h : X.Fits gS) :
    0 ≤ₐ[z.main.G.res gS.v] highCost z X := by
  let r := z.hReg low0_low
  change 0 ≤ₐ[_] r.charge X
  erw [← r.bar_charge]; exact (Rails.good _).floor h

include l in
theorem lowCost_floor {X} (h : X.Fits gS) :
    0 ≤ₐ[z.main.G.res gS.v] lowCost z s X := by
  change 0 ≤ₐ[_] (z.lReg l).charge X
  erw [← Region.bar_charge]; exact (Rails.good _).floor h

theorem roof_of_express {x y c} (e : (z.express l).Ticket x y c) :
    (z.roofTube l).Ticket x y c := by
  exact e

/-- Audience invariant at probe precision. -/
def Paused (X : (z.main.X hiSlot).Flag) :=
  ∀ (P : z.SpectMat), NF.OK P → NF.ht P / z.main.n ≤ (Q 38000000)⁻¹ →
    (QS 36000001).Tiny (X.leak (z.hear P) X).val

theorem express_witness {x y} (e : (z.express l).Link x y) {a}
    (m : gS.Mod a) (n : 0 ≤ a) (h : x.box (gS.res a)) :
    ∃ X, z.High.Projects X x ∧ X.box a ∧ gS.Tiny (highCost z X) := by
  obtain ⟨X,p,_,box,t⟩ := (Rails.good (z.hReg l)).clipped e m n
  change z.High.Projects X (x.clip (gS.res a)) at p
  rw [h.clip] at p
  rw [(z.hReg l).bar_charge] at t
  change (highCost z X).val ≤ₐ[gS.v] _ at t
  have k := z.highCost_floor p.fits
  exact ⟨X,p,box,by rtrop⟩

theorem roof_image {X x y} (e : (z.roofTube l).Link x y) (p : z.High.Projects X x)
    (h : gS.Mod (highCost z X)) :
    (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) y := by
  have q := (z.Pool s).projects_project _ (p.fits.map (z.main.poolHigh s hiSlot))
  rw [e.unique ((z.roofTube_ticket l (c := gS.res (highCost z X))).mpr ⟨X,p,q,by rtrop⟩)]
  exact q

end OAI.NumberTheory.RankCircuits.Archive
