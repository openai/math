/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.DigitGrades
public import OAI.NumberTheory.RankCircuits.Echo.Backlight
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station.Radix
open HX.Obj Aperture Curve Curve.Bundle

variable {z : Station} {p : HPrime} {w y x : ℝˢ}
variable (r : z.Radix p w y x) (h : ℝˢ)

include r in
theorem cutSurj :
    ((z.cut p x w).bar (barLength z h)).Surjective := by
  apply Aperture.epi_outer (f := (z.vy p w x 1).bar (barLength z h))
  rw [←Hom.bar_comp, r.cut_head, Hom.bar_id]
  exact fun _ u => ⟨u,by simp⟩

/-- Contact image of section cut. -/
def contact : CutMap (z.V x) (fieldOf z p w h) :=
  (r.cutSurj h).cutMap.comp ((z.sec x).barDye r.has (barLength z h))

@[legal] theorem legal_contact : Legal (fun p w y x (r : z.Radix p w y x) => r.contact) := by
  unfold contact; legal

theorem contact_apply (U) :
    r.contact h U = ((z.cut p x w).bar (barLength z h)).image
      ((z.sec x).barRed p (barLength z h) U) := rfl

theorem turnout (U) :
    (z.sec w).barRed p (barLength z h) (r.headGrade U) ≤ r.contact h (r.rear.pass ⊤ U) := by
  rw [contact_apply]
  have q := r.cut_leak (bl_nn (h := h)) bl_le (r.headGrade U) (r.rear.pass ⊤ U)
  have s : (z.vx w x 1).image (r.headGrade U) ≤ r.rear.pass ⊤ U := Hom.image_le.mpr le_rfl
  rw [Sub.leak_eq_zero.mpr s, mul_zero] at q
  exact Sub.leak_eq_zero.mp (le_antisymm q (Sub.leak_nonneg ..))


theorem shortfall (U) :
    barLength z h * (r.headGrade U).dim - (r.contact h U).dim ≤
      (z.sec y).rebate (z.sec x) r.rear ⊤ U := by
  apply le_trans _ ((z.sec y).refund_le (z.sec x) r.rear ⊤ U (p := p) r.has)
  let T := ((z.cut p x w).bar (barLength z h)).comp ((z.Vy x p).toBar _)
  have key (V) : T.image ((z.sec x).red p V) = r.contact h V :=
    Hom.image_comp ..
  have bot : T.image ((z.vy p y x (z.shiftCode p w)).image ((z.sec y).red p ⊤)) = ⊥ := by
    unfold T
    rw [Hom.bar_comp_toBar,←Hom.image_comp,Hom.comp_assoc,r.cut_tail]
    rw [eq_bot_iff,Hom.image_le]; intro i u hu; simp
  have spec : (z.sec y).Spec (z.sec x) p r.rear (z.vy p y x (z.shiftCode p w)) :=
    (z.sec_arrow r.tailPass).spec r.has
  rw [spec.refund_eq]
  apply le_trans _ (T.leak_image_le _ _)
  rw [key,Hom.pass, Hom.pass, Hom.image_sup,bot,key,bot_sup_eq]
  have turnout := Sub.dim_mono (r.turnout h U)
  rw [((z.sec w).barRed_free r.has bl_nn bl_le _).dim] at turnout
  exact sub_le_iff_le_add'.mpr
    (turnout.trans (Sub.dim_le_add_leak _ _))


theorem charge (U) (m : z.r.Mod ((z.sec x).d U)) :
    (z.sec x).d U + (barLength z h * (r.headGrade U).dim - (r.contact h U).dim)
      ≤ₐ[z.G.res z.r.v]
      (z.sec y).d (r.tailGrade U) + (z.sec w).d (r.headGrade U) := by
  have rear : (z.sec y).Arrow (z.sec x) r.rear _ := z.sec_arrow r.tailPass
  have front : (z.sec w).Arrow (z.sec x) r.front _ := z.sec_arrow r.headPass
  have a := rear.grade_rebate ⊤ U (by rw [d_top,z.sec_vol];rtrop) m
  have b := front.grade ⊤ (r.rear.pass ⊤ U)
  rw [d_top, z.sec_vol, Hom.stop, top_inf_eq] at a b
  rw [r.exhausted,d_top,z.sec_vol] at b
  rw [←r.tailGrade_apply] at a
  rw [←r.headGrade_apply] at b
  rtrop only [a,b,r.shortfall h U]


include r in
theorem contactVol :
    (fieldOf z p w h).dim = barLength z h * (z.V w).dim := by
  have e := ((z.sec w).barRed_free r.has (bl_nn (h := h)) bl_le ⊤).dim
  rw [Curve.Bundle.barRed, (z.sec w).red_top r.has, Hom.image_top, (toBar_surjective _ _).range,
     Sub.dim_top,Sub.dim_top] at e
  exact e

theorem charge_height (U : (z.V x).Flag) (box : U.Fits z.r)
    (m : ∀ t, z.r.Mod ((z.sec x).d (U.cut t))) :
    (z.sec x).dg U + (barLength z h * (r.headGrade.map U).tr - ((r.contact h).map U).tr)
      ≤ₐ[z.G.res z.r.v]
      (z.sec y).dg (r.tailGrade.map U) + (z.sec w).dg (r.headGrade.map U) := by
  layer t

  by_cases mt : z.r.Mod t
  · right; refine ⟨?_,by rtrop only [mt]⟩
    simp only [CutMap.cut_map,Flag.cut_zero]
    split
    · simp only [d_top,z.sec_vol,sub_zero,Sub.dim_top]
      rw [mul_sub,r.contactVol,sub_sub_sub_cancel_right]
      exact r.charge _ _ (m t)
    · simpa only [d_bot,Sub.dim_bot,sub_zero] using r.charge h _ (m t)
  · left
    have far : U.cut t = (0 : (z.V x).Flag).cut t := by
      obtain ⟨_,mb,b⟩ := box
      rw [Flag.cut_zero]
      split
      · exact b.low (by trop)
      · exact b.high (by trop)
    simp only [CutMap.cut_map,far,Flag.cut_zero]
    split <;> simp


end Station.Radix

namespace Aperture.Fits

variable {z : Station}
variable {s : Slot} {r : Aperture} (f : r.Fits z s)
variable {x : ℝˢ}

theorem shutterBar_ey {a} (ha : r.depth z ≤ a)
    (hx : z.Width x) (hw : r.w ≤ₐ[z.sharp.v] x) :
    (f.shutterBar ha).comp ((z.ey s r.p x).bar a) =
      (f.ok.panelBar ha).comp ((z.cut r.p x r.w).bar a) := by
  apply cancel_epi ((z.Vy x r.p).toBar_surjective a)
  rw [Hom.comp_assoc,Hom.bar_comp_toBar,←Hom.comp_assoc,f.shutterBar_toBar,
      Hom.comp_assoc (f.ok.panelBar ha),Hom.bar_comp_toBar,←Hom.comp_assoc,
      f.ok.panelBar_toBar,f.shutter_ey hx hw]

theorem aperture_leak {a} (ha : r.depth z ≤ a) (hb : a ≤ z.B)
    (hx : z.Width x) (hw : r.w ≤ₐ[z.sharp.v] x) (U V) :
    ((f.ok.panelBar ha).image (((z.cut r.p x r.w).bar a).image ((z.sec x).barRed r.p a U))).leak
      (r.φCut z s V) ≤ a * ((z.ev s x).image U).leak V := by
  rw [←Hom.image_comp,←f.shutterBar_ey ha hx hw,Hom.image_comp,
     ←f.shutterBar_image ha]
  apply (Hom.leak_image_le _ _ _).trans
  exact (z.slot_spec_ev f.live f.ok.has hx 0).barRed_leak
    ((r.depth_nonneg z).trans ha) hb U V


theorem contact_leak {y h} (d : z.Radix r.p r.w y x)
    (ha : r.depth z ≤ barLength z h) (U V) :
    ((f.ok.panelBar ha).image (d.contact h U)).leak (r.φCut z s V) ≤
      barLength z h * ((z.ev s x).image U).leak V :=
  f.aperture_leak ha bl_le d.width (by trop) U V

include f in
theorem plate_leak (U V) :
    (r.plateCut z U).leak (r.φCut z s V) ≤
      r.depth z * ((z.ev s r.w).image U).leak V := by
  have := f.aperture_leak le_rfl (r.depth_le z) f.ok.width (by trop) U V
  rwa [cut_self f.ok.has f.ok.width,Hom.bar_id,Screen.image_id,f.ok.panelBar_image] at this

end Aperture.Fits
end OAI.NumberTheory.RankCircuits.Square
