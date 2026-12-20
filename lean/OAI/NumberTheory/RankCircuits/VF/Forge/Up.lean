/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Extract
public import OAI.NumberTheory.RankCircuits.VF.Entry

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

variable {x : ℝˢ}
variable [SQ.Tight] [SQ.Soundness]
open scoped Square.CastFees

def globalHeat (U : z.vf.space.Sub) := -(z.vf.globalSec.d U).val / z.vf.len

namespace Kindled
variable (h : Kindled X Z)
include h

open scoped HX.Sizes in
omit [SQ.Tight] [SQ.Soundness] in
theorem globalHeat_bound (u) :
    globalHeat (Z.cut u) ≤ Q 4110 := by
  have e := (h.clean.cut u).bound ⊥
  rw [Curve.Bundle.d_bot] at e
  unfold globalHeat
  xrtrop only [e,z.vf.dim_space]

theorem section_upper (hx : Wide x) (u) :
    -((z.main.sec x).d (((extract Z).K x).cut u)).val / x
      ≤ₐ[gS.v] globalHeat (Z.cut u) := by
  rw [h.cutK hx.sized]
  unfold globalHeat
  have e := SQ.Tight.source_lower (h.clean.cut u).toRegular (b:=x)
    (by xtrop only [hx]) (by xtrop only [hx])
  xtrop only [hx,e,h.loss_bound hx.sized u]

theorem budgetK (hx : Wide x) (u) :
    -(z.main.sec x).d (((extract Z).K x).cut u) / z.main.G.res x
      ≤ z.main.G.res (Q 4200) := by
  xrtrop only [hx,h.section_upper hx u,h.globalHeat_bound u]

theorem high_delta {u} {U} (d : z.vf.Depicts hiSlot (Z.cut u) U) :
    ((z.vf.source hiSlot.mu (Z.cut u)).delta U).val ≤ wickRatio * Q 3900 := by
  have hf : hiSlot.Good z.vf.f := by xtrop only []
  have e := d.ev_source hf (h.clean.cut u) (b:=hiSlot.mu) (by xtrop only []) (by xtrop only [])
  have l : z.main.Live hiSlot := by xtrop only []
  rw [z.main.ev_self l,
    show (Hom.id _).image (z.vf.source hiSlot.mu (Z.cut u)) = _ from Iso.image_refl _] at e
  have dim : U.dim =ₐ[z.main.G.res pin.v]
      z.main.G.res hiSlot.mu * ((Z.cut u).dim / z.main.G.res z.vf.len) := by
    have n : 0 < z.vf.len ∧ z.main.G.Mod z.vf.len ∧ z.main.G.Mod z.vf.len⁻¹ := by xtrop only []
    have m : pin.Mod hiSlot.mu ∧ pin.Mod hiSlot.mu⁻¹ ∧ 0 < hiSlot.mu := by xtrop only []
    xrtrop -triggers only [m,n,edge_v (pin_G z),pin_f z,Scale.res_approx n.2.1,
      pin_G z,Scale.res_approx (m.1.mono (pin_G z)),d.dim hf]
  let V := z.vf.source hiSlot.mu (Z.cut u)
  rw [show V.delta U = 2 * V.leak U + (U.dim - V.dim) by
    rw [Sub.delta,Sub.leak_eq,Sub.leak_eq,sup_comm]
    ring]
  have t : wickRatio * Q 3800 ≺ wickRatio * Q 3900 ∧ 0 < wickRatio * Q 3900 ∧
      pin.Mod (wickRatio * Q 3900)⁻¹ := by xtrop only []
  dsimp [V]
  xrtrop -triggers only [t,pin_f z,pin_G z,edge_v (pin_G z),
    e.tiny,dim,z.vf.loss_eq l.mu (Z.cut u),h.loss_bound (x:=hiSlot.mu) (by xtrop only []) u]

theorem high_global {u} {U} (d : z.vf.Depicts hiSlot (Z.cut u) U) :
    globalHeat (Z.cut u) ≤ₐ[gS.v] -((z.vf.body hiSlot 0).d U).val / hiSlot.mu := by
  have hf : hiSlot.Good z.vf.f := by xtrop only []
  have e := SQ.Tight.source_upper (h.clean.cut u).toRegular (b:=hiSlot.mu)
    (by xtrop only []) (by xtrop only []) U
  have le := z.vf.body_le hf z.vf.f.mod_zero d.paid
  have f := (z.vf.toFixture.base_sec (s:=hiSlot) (by xtrop only [])).change U
  unfold globalHeat
  have t : gS.Tiny (z.vf.tax hiSlot / hiSlot.mu) := by xtrop only []
  have r : gS.Tiny ((wickRatio * Q 3800 + wickRatio * Q 3900) / hiSlot.mu) ∧
      0 < spark ∧ gS.Mod spark ∧ pin.Mod hiSlot.mu⁻¹ ∧ 0 < hiSlot.mu := by xtrop only []
  have v : pin ≤ z.vf.W ∧ pin ≤ z.main.u ∧ gS ≤ pin := by xtrop only []
  xtrop -triggers only [v,pin_f z,t,r,e,le,f,h.high_delta d,h.loss_bound (x:=hiSlot.mu) (by xtrop only []) u]

theorem section_high (hx : Wide x) {u} {U} (d : z.vf.Depicts hiSlot (Z.cut u) U) :
    -(z.main.sec x).d (((extract Z).K x).cut u) / z.main.G.res x
      ≤ₐ[z.main.G.res gS.v] -(z.vf.body hiSlot 0).d U / z.main.G.res hiSlot.mu := by
  have m : Sized hiSlot.mu := by xtrop only []
  xrtrop -triggers only [m,hx.sized,Scale.res_approx (m.2.1.mono (pin_G z)),
    Scale.res_approx (hx.sized.2.1.mono (pin_G z)),pin_G z,gS_G z,
    edge_v (gS_G z),(h.section_upper hx u).trans (h.high_global d)]

theorem critical_cost (hx : Wide x) (port : z.vf.Portrait hiSlot Z R) (r : R.box amplitude) :
    sectionCost z x ((extract Z).K x) ≤ₐ[z.main.G.res gS.v] highCost z R := by
  have k := dial_box (h.onK x)
  unfold sectionCost highCost
  layer u
  by_cases eu : |u| ≤ amplitude
  · refine Or.inr ⟨?_,by xrtrop only [eu]⟩
    rw [Flag.cut_zero,Flag.cut_zero]
    split
    · have v : -(z.vf.body hiSlot 0).d ⊤ / z.main.G.res hiSlot.mu =ₐ[z.main.G.res brisk.v] 0 :=
        (z.hReg low0_low).expense_top
      rw [(z.main.sec x).d_top,z.main.sec_vol,sub_zero]
      xrtrop -triggers only [v,gS_brisk,edge_v (gS_G z),edge_v (brisk_G z),
        h.section_high hx (port.cut u)]
    · rw [Curve.Bundle.d_bot,Curve.Bundle.d_bot,sub_zero,sub_zero]
      exact h.section_high hx (port.cut u)
  · left
    rw [Flag.cut_zero,Flag.cut_zero]
    split
    · have t : u ≤ -amplitude := by xtrop
      simp [k.low t,r.low t]
    · have t : amplitude < u := by xtrop
      simp [k.high t,r.high t]

theorem height (hx : Wide x) :
    sectionCost z x ((extract Z).K x) ≤ₐ[z.main.G.res mist.v] highCost z X := by
  obtain ⟨R,d,port,f⟩ := h.high
  apply AlmostLE.trans _ ((high_fuel h.clean.fixed R).trans f)
  xrtrop -triggers only [h.critical_cost hx port (dial_box d),
    mist_gS,edge_v (mist_G z),edge_v (gS_G z)]

end Kindled

end OAI.NumberTheory.RankCircuits.VF.Forge
