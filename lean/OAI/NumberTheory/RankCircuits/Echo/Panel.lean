/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Aperture
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
variable {z : Station} {r : Aperture}

theorem panel_dim (r : Aperture) (z : Station) (U : (z.Vy r.w r.p).Sub) :
    ((r.panel z).image U).dim =
      ((z.arc r.p r.w r.a r.b).image U).leak ((z.Vy r.w r.p).rollIm (r.depth z)) := by
  rw [←Obj.Sub.leak_bot, Hom.leak_image, Hom.preimage_bot, panel_ker, Hom.leak_image, blind]

theorem panel_roll (r : Aperture) (z : Station) :
    (z.Vy r.w r.p).rollIm (r.depth z) ≤ (r.panel z).ker := by
  rw [panel_ker, blind, ←Hom.image_le, Hom.image_rollIm]
  exact Obj.Sub.roll_le_rollIm ..


theorem OK.panel_arc (h : r.OK z) :
    (r.panel z).comp (z.arc r.p r.w r.a r.b) = r.panel z := by
  ext x
  rw [Hom.comp_apply, ←sub_eq_zero, ←Hom.apply_sub, ←Hom.mem_ker, panel_ker, blind, Hom.mem_preimage,
    Hom.apply_sub, (z.arc_on h.has h.width h.pos).comp_apply, min_self, sub_self]
  simp

theorem OK.free (h : r.OK z) :
    (r.chamber z).Free (r.depth z) (z.G.res (r.w * r.mass)) := by
  let a := z.arc r.p r.w r.a r.b
  have proj : a.Projector := (z.arc_on h.has h.width h.pos).proj _
  change (⊤ : (r.chamber z).Sub).Free _ _
  have : (r.panel z).image a.range = ⊤ := by
    rw [←Hom.image_top, ←Hom.image_comp, show (r.panel z).comp a = _ from h.panel_arc,
        Hom.image_top,(r.panel_surj z).range]
  rw [←this]
  have hf : a.range.Free z.B (z.G.res (r.w * r.mass)) :=
    z.arc_free h.has h.width h.pos h.le h.band
  apply hf.image_prefix (r.depth_nonneg z) (r.depth_le z)
  apply le_antisymm
  · intro i x hx
    obtain ⟨hr,hk⟩ := Obj.Sub.mem_inf.mp hx
    rw [panel_ker, blind, Hom.mem_preimage] at hk
    have e := proj.mem_range.mp hr
    rw [e] at hk
    obtain ⟨y,rfl⟩ := Obj.mem_rollIm.mp hk
    exact Obj.Sub.mem_roll.mpr ⟨a y, a.apply_mem_range y, by rw [←Hom.apply_roll, e]⟩
  · exact le_inf (Obj.Sub.roll_le_self ..) ((Obj.Sub.roll_le_rollIm ..).trans (r.panel_roll z))

theorem OK.dim (h : r.OK z) :
    (r.chamber z).dim = z.G.res (r.h * (r.w * r.mass)) := by
  rw [h.free.dim, h.depth, ←Scale.res_mul (by trop) (by rtrop [h.mass])]

theorem OK.panel_preimage (h : r.OK z) {t} (ht : t ≤ r.depth z) :
    (r.panel z).preimage ((r.chamber z).rollIm t) =
      (z.arc r.p r.w r.a r.b).preimage ((z.Vy r.w r.p).rollIm t) := by
  apply le_antisymm
  · rw [←Obj.Sub.roll_top, ←(r.panel_surj z).range, ←Hom.image_rollIm, Hom.preimage_image]
    apply sup_le
    · rw [panel_ker, blind]
      exact Hom.preimage_mono _ (Obj.rollIm_anti _ ht)
    · rw [←Hom.image_le, Hom.image_rollIm]
      exact Obj.Sub.roll_le_rollIm ..
  · rw [←h.panel_arc, Hom.preimage_comp]
    apply Hom.preimage_mono
    rw [←Hom.image_le, Hom.image_rollIm, (r.panel_surj z).range]
    exact le_rfl

end Aperture
end OAI.NumberTheory.RankCircuits.Square
