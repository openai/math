/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Aperture

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
variable {z : Station} {r : Aperture} {s : Slot}

theorem Fits.wide (h : r.Fits z s) : z.Width (s.t*r.p.log) := by
  rtrop [z.log_mod _ h.ok.has]

theorem Fits.ww (h : r.Fits z s) : r.w ≤ₐ[z.sharp.v] s.t*r.p.log := by
  have x := h.2.2.2
  have : r.w ≤ s.t*r.p.log :=
    (le_add_of_nonneg_right (by trop : 0 ≤ r.h*s.b)).trans x
  rtrop

theorem OK.step (h : r.OK z) : r.w =ₐ[z.sharp.v] z.fare r.p (z.step r.p r.w) := by
  rtrop [z.log_mod _ h.has]


theorem OK.arc (h : r.OK z) (hs : r.Aligned s) {x} (hx : z.Width x) :
    z.arc r.p x s.a s.b = z.arc r.p x r.a r.b := by
  obtain ⟨k,ha,hb⟩ := hs
  rw [ha,hb,z.arc_shift h.has hx h.pos]

theorem Fits.preimage (h : r.Fits z s) {x} (hx : z.Width x) (hw : r.w ≤ₐ[z.sharp.v] x)
    {e : ℕˢ} (he : r.w =ₐ[z.sharp.v] z.fare r.p e) :
    (z.ey s r.p x).preimage
      ((z.powY s r.p .canon e).range ⊔ (z.Y s r.p .canon).rollIm (r.depth z))
    = ((r.panel z).comp (z.cut r.p x r.w)).ker := by
  rw [h.ok.depth,
      z.ey_prefix_eq h.live h.ok.has hx h.ok.width hw he (by trop) (by rtrop),
      h.ok.arc h.aligned h.ok.width, Hom.preimage_comp,
      ←Hom.preimage_bot, Hom.preimage_comp, Hom.preimage_bot, panel_ker, ←h.ok.depth]
  rfl

theorem Fits.descends (h : r.Fits z s) {x} (hx : z.Width x) (hw : r.w ≤ₐ[z.sharp.v] x) :
    (z.ey s r.p x).ker ≤ ((r.panel z).comp (z.cut r.p x r.w)).ker := by
  rw [←h.preimage hx hw h.ok.step, ←Hom.preimage_bot]
  exact Hom.preimage_mono _ bot_le


def atWidth (h : r.Fits z s) {x} (hx : z.Width x)
    (hw : s.t*r.p.log ≤ₐ[z.sharp.v] x) :
    z.Y s r.p .canon ⟶ₕ r.chamber z :=
  (z.ey s r.p x).epiDesc ((r.panel z).comp (z.cut r.p x r.w))
    (z.ey_surj h.live h.ok.has hx hw) (h.descends hx (by rtrop [h.ww]))

open Classical in
def shutter (r : Aperture) (z : Station) (s : Slot) : z.Y s r.p .canon ⟶ₕ r.chamber z :=
  if h : r.Fits z s then atWidth h h.wide (by trop) else 0

@[legal] theorem legal_shutter : Legal (fun r => shutter r z) := by
  unfold shutter atWidth
  legal

private theorem atWidth_ey (h : r.Fits z s) {x} (hx : z.Width x)
    (hw : s.t*r.p.log ≤ₐ[z.sharp.v] x) :
    (atWidth h hx hw).comp (z.ey s r.p x) = (r.panel z).comp (z.cut r.p x r.w) := by
  ext; simp [atWidth]

private theorem atWidth_narrow (h : r.Fits z s) {x y} (hx : z.Width x)
    (hw : s.t*r.p.log ≤ₐ[z.sharp.v] x) (hy : z.Width y)
    (wy : r.w ≤ₐ[z.sharp.v] y) (yx : y ≤ₐ[z.sharp.v] x) :
    (atWidth h hx hw).comp (z.ey s r.p y) = (r.panel z).comp (z.cut r.p y r.w) := by
  have e := z.ey_vy h.live h.ok.has (hy.pass hx yx)
  rw [z.verY_one h.live h.ok.has z.valid_canon, Hom.id_comp] at e
  rw [←e, ←Hom.comp_assoc, atWidth_ey, Hom.comp_assoc,
    ←z.cut_comp h.ok.has h.ok.width hy hx wy yx,
    Hom.comp_assoc, z.cut_vy h.ok.has hy hx yx, Hom.comp_id]

theorem cancel_epi {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {g g' : Y ⟶ₕ Z}
    {f : X ⟶ₕ Y} (h : f.Surjective) (e : g.comp f = g'.comp f) : g = g' := by
  ext y
  obtain ⟨x,rfl⟩ := h y
  rw [←Hom.comp_apply, e, Hom.comp_apply]

private theorem shutter_eq (h : r.Fits z s) {x} (hx : z.Width x)
    (hw : s.t*r.p.log ≤ₐ[z.sharp.v] x) : r.shutter z s = atWidth h hx hw := by
  apply cancel_epi (z.ey_surj h.live h.ok.has h.wide (by trop))
  rw [shutter, dite_eq_left h, atWidth_ey, atWidth_narrow h hx hw h.wide h.ww hw]

theorem Fits.shutter_ey (h : r.Fits z s) {x} (hx : z.Width x) (hw : r.w ≤ₐ[z.sharp.v] x) :
    (r.shutter z s).comp (z.ey s r.p x) = (r.panel z).comp (z.cut r.p x r.w) := by
  let y := max x (s.t*r.p.log)
  have hy : z.Width y := by unfold y; rtrop [h.wide]
  have b : s.t*r.p.log ≤ₐ[z.sharp.v] y := by unfold y; rtrop
  rw [shutter_eq h hy b, atWidth_narrow h hy b hx hw (by unfold y; rtrop)]

theorem Fits.shutter_ker (h : r.Fits z s) {e : ℕˢ} (he : r.w =ₐ[z.sharp.v] z.fare r.p e) :
    (r.shutter z s).ker =
      (z.powY s r.p .canon e).range ⊔ (z.Y s r.p .canon).rollIm (r.depth z) := by
  have heye := z.ey_surj h.live h.ok.has h.wide (by trop)
  rw [←heye.image_preimage ((r.shutter z s).ker),
      ←Hom.preimage_bot, ←Hom.preimage_comp, h.shutter_ey h.wide h.ww,
      Hom.preimage_bot, ←h.preimage h.wide h.ww he, heye.image_preimage]

theorem Fits.shutter_roll (h : r.Fits z s) :
    (z.Y s r.p .canon).rollIm (r.depth z) ≤ (r.shutter z s).ker := by
  rw [h.shutter_ker h.ok.step]
  exact le_sup_right

theorem epi_outer {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {g : Y ⟶ₕ Z}
    {f : X ⟶ₕ Y} (h : (g.comp f).Surjective) : g.Surjective := by
  intro i z; obtain ⟨x,rfl⟩ := h z; exact ⟨f x, by simp⟩

theorem cut_surj {p x y} (hp : z.Has p) (hx : z.Width x)
    (hy : z.Width y) (le : x ≤ₐ[z.sharp.v] y) : (z.cut p y x).Surjective := by
  apply epi_outer (f := z.vy p x y 1)
  rw [z.cut_vy hp hx hy le]
  intro i a; exact ⟨a, by simp⟩

theorem cut_self {p x} (hp : z.Has p) (hx : z.Width x) :
    z.cut p x x = Hom.id _ := by
  apply cancel_epi (cut_surj hp hx hx (by trop))
  rw [Hom.id_comp, z.cut_comp hp hx hx hx (by trop) (by trop)]

theorem Fits.shutter_ey_self (h : r.Fits z s) :
    (r.shutter z s).comp (z.ey s r.p r.w) = r.panel z := by
  rw [h.shutter_ey h.ok.width (by trop), cut_self h.ok.has h.ok.width, Hom.comp_id]

theorem Fits.shutter_surj (h : r.Fits z s) : (r.shutter z s).Surjective :=
  epi_outer (f := z.ey s r.p r.w) (h.shutter_ey_self.symm ▸ r.panel_surj z)

/-- Compatible slot thinning. -/
theorem Fits.shutter_resY (h : r.Fits z s) {t : Slot} (ht : r.Fits z t) (le : t ≤ s) :
    (r.shutter z t).comp (z.resY s t r.p .canon) = r.shutter z s := by
  apply cancel_epi (z.ey_surj h.live h.ok.has h.wide (by trop))
  rw [Hom.comp_assoc, z.resY_ey h.live le h.ok.has h.wide,
    h.shutter_ey h.wide h.ww, ht.shutter_ey h.wide h.ww]

end Aperture
end OAI.NumberTheory.RankCircuits.Square
