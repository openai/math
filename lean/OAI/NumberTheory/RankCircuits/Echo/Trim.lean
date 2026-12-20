/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Shutter
public import OAI.NumberTheory.RankCircuits.Echo.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
variable {r : Aperture} {z : Station} {w h : ℝˢ} {s : Slot}

abbrev crop (r : Aperture) (w h : ℝˢ) := {r with w,h}

@[trop_unfold] def CanTrim (r : Aperture) (z : Station) (w h : ℝˢ) :=
  r.OK z ∧ 0 ≤ w ∧ w ≤ r.w ∧ 0 ≤ h ∧ h ≤ r.h

@[legal] theorem legal_CanTrim : Legal (fun r => CanTrim r z) := by unfold CanTrim; legal

theorem CanTrim.crop_ok (t : r.CanTrim z w h) : (r.crop w h).OK z := by
  unfold OK crop
  dsimp only
  obtain ⟨⟨a,b,c,d,e,f,g,i⟩,p,q,u,v⟩ := t
  exact ⟨a,b,c,d,p,q.trans f,u,v.trans i⟩

theorem CanTrim.width (t : r.CanTrim z w h) : z.Width w := t.crop_ok.width

theorem CanTrim.depth (t : r.CanTrim z w h) : (r.crop w h).depth z ≤ r.depth z := by
  rw [t.crop_ok.depth,t.1.depth]
  change z.G.res h ≤ _
  rtrop

theorem CanTrim.crop_fits (t : r.CanTrim z w h) (f : r.Fits z s) : (r.crop w h).Fits z s :=
  ⟨t.crop_ok,f.live,f.aligned,
    (add_le_add t.2.2.1 (mul_le_mul_of_nonneg_right t.2.2.2.2 s.b_pos.le)).trans f.2.2.2⟩


theorem CanTrim.descends (t : r.CanTrim z w h) :
    (r.panel z).ker ≤ (((r.crop w h).panel z).comp (z.cut r.p r.w w)).ker := by
  rw [panel_ker, ←Hom.preimage_bot, Hom.preimage_comp, Hom.preimage_bot, panel_ker,
    blind, blind, ←Hom.preimage_comp]
  change _ ≤ ((z.arc r.p w r.a r.b).comp _).preimage _
  rw [←z.cut_arc t.1.has t.width t.1.width (by trop) t.1.pos, Hom.preimage_comp]
  apply Hom.preimage_mono
  rw [←Hom.image_le, Hom.image_rollIm]
  exact (Obj.Sub.roll_le_rollIm ..).trans (Obj.rollIm_anti _ t.depth)

open Classical in
def trim (r : Aperture) (z : Station) (w h : ℝˢ) :
    r.chamber z ⟶ₕ (r.crop w h).chamber z :=
  if t : r.CanTrim z w h then
    (r.panel z).epiDesc (((r.crop w h).panel z).comp (z.cut r.p r.w w)) (r.panel_surj z) t.descends
  else 0

@[legal] theorem legal_trim : Legal (fun r => trim r z) := by unfold trim; legal

theorem CanTrim.trim_panel (t : r.CanTrim z w h) :
    (r.trim z w h).comp (r.panel z) = ((r.crop w h).panel z).comp (z.cut r.p r.w w) := by
  rw [trim, dite_eq_left t]
  ext; simp

theorem CanTrim.trim_surj (t : r.CanTrim z w h) : (r.trim z w h).Surjective := by
  apply epi_outer (f := r.panel z)
  rw [t.trim_panel]
  exact ((r.crop w h).panel_surj z).comp (cut_surj t.1.has t.width t.1.width (by trop))

theorem CanTrim.trim_comp (t : r.CanTrim z w h) {w' h'}
    (t' : (r.crop w h).CanTrim z w' h') :
    ((r.crop w h).trim z w' h').comp (r.trim z w h) = r.trim z w' h' := by
  have le : w' ≤ w := t'.2.2.1
  have t0 : r.CanTrim z w' h' :=
    ⟨t.1,t'.2.1,le.trans t.2.2.1,t'.2.2.2.1,t'.2.2.2.2.trans t.2.2.2.2⟩
  apply cancel_epi (r.panel_surj z)
  rw [t0.trim_panel, Hom.comp_assoc, t.trim_panel, ←Hom.comp_assoc, t'.trim_panel, Hom.comp_assoc,
    ←z.cut_comp t.1.has t'.width t.width t.1.width (by trop) (by trop)]

theorem CanTrim.trim_shutter (t : r.CanTrim z w h) (f : r.Fits z s) :
    (r.trim z w h).comp (r.shutter z s) = (r.crop w h).shutter z s := by
  have g := t.crop_fits f
  apply cancel_epi (z.ey_surj f.live f.ok.has f.wide (by trop))
  rw [Hom.comp_assoc, f.shutter_ey f.wide f.ww, ←Hom.comp_assoc, t.trim_panel, Hom.comp_assoc,
      z.cut_comp t.1.has t.width t.1.width f.wide (by trop) f.ww]
  exact (g.shutter_ey g.wide g.ww).symm

theorem CanTrim.trim_depth_panel (t : r.CanTrim z r.w h) :
    (r.trim z r.w h).comp (r.panel z) = (r.crop r.w h).panel z := by
  rw [t.trim_panel, cut_self t.1.has t.width, Hom.comp_id]

theorem CanTrim.trim_depth_ker (t : r.CanTrim z r.w h) :
    (r.trim z r.w h).ker = (r.chamber z).rollIm ((r.crop r.w h).depth z) := by
  suffices e : (r.panel z).preimage (r.trim z r.w h).ker =
              (r.panel z).preimage ((r.chamber z).rollIm ((r.crop r.w h).depth z)) by
    have q := congrArg (r.panel z).image e
    simpa only [(r.panel_surj z).image_preimage] using q
  rw [←Hom.preimage_bot, ←Hom.preimage_comp, t.trim_depth_panel, Hom.preimage_bot, panel_ker,
      t.1.panel_preimage t.depth]
  rfl

theorem OK.trim_self (u : r.OK z) : r.trim z r.w r.h = Hom.id _ := by
  have t : r.CanTrim z r.w r.h := ⟨u, by trop⟩
  apply cancel_epi (r.panel_surj z)
  rw [t.trim_depth_panel, Hom.id_comp]

end Aperture
end OAI.NumberTheory.RankCircuits.Square
