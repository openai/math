/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Orbit
public import OAI.NumberTheory.RankCircuits.Echo.Exposure

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Aperture
open HX.Obj

variable {z : Station} {p : HPrime} {w h a b x : ℝˢ}

/-- A valid screen. -/
@[trop_unfold] def Screen (z : Station) (p : HPrime) (w h : ℝˢ) :=
  z.Has p ∧ 0 ≤ w ∧ w ≤ z.d.v^4 ∧ 0 ≤ h ∧ h ≤ z.bar

theorem Screen.ok (s : Screen z p w h) (ab : Shell p a b) :
    OK ⟨p,a,b,w,h⟩ z :=
  ⟨s.1,ab.1,ab.2.1,ab.2.2,s.2⟩

theorem OK.screen {r : Aperture} (h : r.OK z) : Screen z r.p r.w r.h :=
  ⟨h.1,h.2.2.2.2⟩

theorem Screen.width (s : Screen z p w h) : z.Width w := by trop

def barLength (z : Station) (h : ℝˢ) : z.G.R :=
  z.G.res' (min z.bar (max 0 h)) (by trop)

@[legal] theorem legal_barLength : Legal (barLength z) := by unfold barLength; legal

theorem bl_nn : 0 ≤ barLength z h := by unfold barLength Scale.res'; rtrop
theorem bl_le : barLength z h ≤ z.B := by unfold barLength Scale.res' Params.B; rtrop

theorem Screen.bl (s : Screen z p w h) : barLength z h = z.G.res h := by
  apply congrArg z.G.res; trop



abbrev fieldOf (z : Station) (p : HPrime) (w h : ℝˢ) := (z.Vy w p).bar (barLength z h)

/-- Viewer onto a chamber. -/
def viewer (r : Aperture) (z : Station) : fieldOf z r.p r.w r.h ⟶ₕ r.chamber z :=
  (r.panel z).barDesc (r.panel_roll z)

/-- Projector onto that same chamber's range. -/
def focus (z : Station) (p : HPrime) (w h a b : ℝˢ) : fieldOf z p w h ⟶ₕ fieldOf z p w h :=
  (z.arc p w a b).bar (barLength z h)

@[legal] theorem legal_fieldOf : Legal (fieldOf z) := by unfold fieldOf; legal
@[legal] theorem legal_viewer : Legal (fun r => viewer r z) := by unfold viewer; legal
@[legal] theorem legal_focus : Legal (focus z) := by unfold focus; legal

variable (r : Aperture) (z)

theorem viewer_toBar :
    (r.viewer z).comp ((z.Vy r.w r.p).toBar _) = r.panel z := by
  ext; simp [viewer]

theorem viewer_surj : (r.viewer z).Surjective := by
  apply epi_outer (f := (z.Vy r.w r.p).toBar _)
  rw [viewer_toBar]
  exact r.panel_surj z

theorem viewer_ker : (r.viewer z).ker = (focus z r.p r.w r.h r.a r.b).ker := by
  let T := (z.Vy r.w r.p).toBar (barLength z r.h)
  have eq : T.preimage (r.viewer z).ker = T.preimage (focus z r.p r.w r.h r.a r.b).ker := by
    dsimp only [T]

    rw [←Hom.preimage_bot, ←Hom.preimage_bot, ←Hom.preimage_comp, ←Hom.preimage_comp,
      viewer_toBar, Hom.preimage_bot, panel_ker, focus, Hom.bar_comp_toBar, Hom.preimage_comp,
      Hom.preimage_bot, toBar_ker]
    rfl
  have surj : T.Surjective := toBar_surjective ..
  have := congrArg T.image eq
  rwa [surj.image_preimage,surj.image_preimage] at this

theorem viewer_dim (U) : ((r.viewer z).image U).dim = ((focus z r.p r.w r.h r.a r.b).image U).dim := by
  rw [←Sub.leak_bot, Hom.leak_image, Hom.preimage_bot, viewer_ker]
  rw [←Sub.leak_bot, Hom.leak_image, Hom.preimage_bot]

variable {r z}

namespace Screen
variable (s : Screen z p w h)
include s

theorem focus_full (ha : 0 < a) :
    focus z p w h a (a*p.num) = Hom.id _ := by
  rw [focus, (z.arc_on s.1 s.width ha).right, Hom.bar_id]

theorem focus_step (ab : Shell p a b) (ax : a ≤ x) (xb : x ≤ b) :
    focus z p w h a b = focus z p w h a x + focus z p w h x b := by
  unfold focus
  rw [←Hom.bar_add, ←z.arc_step s.1 s.width ab.1 ax xb ab.2.2]

  rw [RadialView.slice, add_sub_cancel]

theorem focus_both (ab : Shell p a b) (ax : a ≤ x) (xb : x ≤ b) (U) :
    (focus z p w h a b).image U ≤
      (focus z p w h a x).image U ⊔ (focus z p w h x b).image U := by
  rw [s.focus_step ab ax xb, Hom.image_le]
  intro i y hy
  rw [Hom.mem_preimage, Hom.add_apply]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hy,_,Hom.mem_image_of_mem _ hy,rfl⟩

theorem dim_image_step (ab : Shell p a b) (ax : a ≤ x) (xb : x ≤ b) (U) :
    ((focus z p w h a b).image U).dim ≤
      ((focus z p w h a x).image U).dim + ((focus z p w h x b).image U).dim := by
  refine (Sub.dim_mono (s.focus_both ab ax xb U)).trans ?_
  rw [←Sub.dim_inf_add_sup]
  exact le_add_of_nonneg_left (Sub.dim_nonneg _)

theorem chamber_dim (ab : Shell p a b) :
    ((mk p a b w h).chamber z).dim = z.G.res (h * (w * fraction p a b)) :=
  (s.ok ab).dim

theorem focus_dim (ab : Shell p a b) :
    (focus z p w h a b).range.dim = z.G.res (h * (w * fraction p a b)) := by
  have e := viewer_dim z ⟨p,a,b,w,h⟩ ⊤
  rw [Hom.image_top, (viewer_surj z _).range, Sub.dim_top, Hom.image_top, s.chamber_dim ab] at e
  exact e.symm


theorem chamber_dim_step (ab : Shell p a b) (ax : a ≤ x) (xb : x ≤ b) :
    ((mk p a b w h).chamber z).dim =
      ((mk p a x w h).chamber z).dim + ((mk p x b w h).chamber z).dim := by
  have l := ab.left ax xb
  have r := ab.right ax xb
  rw [s.chamber_dim ab, s.chamber_dim l, s.chamber_dim r,
    ab.fraction_add ax, mul_add, mul_add, Scale.res_add
      (by rtrop [(ab.left ax xb).fraction_bounds]) (by rtrop [(ab.right ax xb).fraction_bounds])]

omit s in
theorem image_id {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (U : V.Sub) : (Hom.id V).image U = U := by
  ext
  simp [Hom.mem_image]

theorem field_dim : (fieldOf z p w h).dim = z.G.res (h*w) := by
  have t := s.focus_dim (Shell.full p zero_lt_one)
  rw [s.focus_full zero_lt_one, ←Hom.image_top, image_id, Sub.dim_top, Shell.fraction_full p zero_lt_one,
      mul_one] at t
  exact t

end Screen

theorem OK.viewer_barRed (ho : r.OK z) (U) :
    (r.viewer z).image ((z.sec r.w).barRed r.p (barLength z r.h) U) = r.plateCut z U :=
  ho.panelBar_image le_rfl U

theorem OK.viewer_push (ho : r.OK z) (F) :
    (r.viewer_surj z).push ((z.sec r.w).barDy r.p (barLength z r.h) F) = r.plate z F :=
  ho.panelBar_push le_rfl F

end Aperture
end OAI.NumberTheory.RankCircuits.Square
