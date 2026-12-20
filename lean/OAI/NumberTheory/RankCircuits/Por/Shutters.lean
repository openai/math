/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Pane
public import OAI.NumberTheory.RankCircuits.Por.Density

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

variable (W : Size w ε) (H : Size h ε)

lemma rect_reel (t) :
    (S.rect W H).base.cut t = ((r.pane w h).panel z.main).image (S.reel w t) := by
  rw [S.rect_cut,S.cut_section]
  rfl

lemma density_rect (t) :
    ((S.rect W H).base.cut t).dim =ₐ[z.main.G.res gS.v] S.area w h * S.dens t := by
  rw [S.rect_reel,Aperture.panel_dim,(S.ok W H).depth,area,mul_assoc]
  exact (S.reel_arc W H t).1

lemma shutter (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) :
    Wire (S.root ha) (S.rectM W H) ((r.pane w h).shutter z.main a) := by
  refine ⟨f.shutter_surj,S.shutter_link W H ha f, fun t => ?_⟩
  have X := S.width ha
  have dead := (S.rect_block W H).free.kill
  apply (S.ey_image ha _ X le_rfl H dead t).symm.trans
  change _ ≡ₐ[gS] (S.rect W H).base.cut t
  rw [S.rect_reel,f.shutter_ey f.wide f.ww,Hom.image_comp,
    ← dead_image dead, ← dead_image dead _ (S.reel w t)]
  exact ee_image _ (S.dawn.cut_reel (S.inspect H) (S.regular W) (S.regular X).sized f.ww _)


lemma bar_shutter (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a)
    {d} (D : Size d ε) (u : r.tube z.main a d ⟶ₕ r.room z.main w h)
    (e : u.comp (r.into z.main a d) = (r.pane w h).shutter z.main a) :
    Bridge (S.bar ha D) (S.rect W H) u :=
  ((S.inlet ha d).cancel (by rw [e]; exact S.shutter W H ha f)).bridge

lemma hatch (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) :
    ∃ u, Bridge (S.bar ha H) (S.rect W H) u :=
  let le := f.ok.depth.le
  ⟨f.shutterBar le, S.bar_shutter W H ha f _ _ (f.shutterBar_toBar le)⟩

variable {u d : ℝˢ}

include S W H in
lemma trimmer (U : Size u ε) (D : Size d ε) (x : u ≤ w) (y : d ≤ h) :
    (r.pane w h).CanTrim z.main u d := ⟨S.ok W H,U.1.le,x,D.1.le,y⟩

lemma trim_wire (U : Size u ε) (D : Size d ε) (x : u ≤ w) (y : d ≤ h) :
    Wire (S.rectM W H) (S.rectM U D) ((r.pane w h).trim z.main u d) := by
  obtain ⟨_,ha,f,_⟩ := S.fitting W H 0
  have t := S.trimmer W H U D x y
  apply (S.shutter W H ha f).cancel
  rw [t.trim_shutter f]
  exact S.shutter U D ha (t.crop_fits f)


lemma trim (U : Size u ε) (D : Size d ε) (x : u ≤ w) (y : d ≤ h) :
    Bridge (S.rect W H) (S.rect U D) ((r.pane w h).trim z.main u d) :=
  (S.trim_wire W H U D x y).bridge

lemma length_split {v e} (U : Size u ε) (D : Size d ε) (V : Size v ε) (E : Size e ε)
    (areas : S.area w h = S.area u d + S.area v e) (t) :
    ((S.rect W H).base.cut t).dim ≤ₐ[S.board.prec]
      ((S.rect U D).base.cut t).dim + ((S.rect V E).base.cut t).dim := by
  apply (S.density_rect W H t).le.trans
  rw [areas,add_mul]
  exact ((S.density_rect U D t).add (S.density_rect V E t)).symm.le

lemma horizontal {e} (D : Size d ε) (E : Size e ε) (sum : h = d + e) :
    Split (S.rect W H) (S.rect W D) (S.rect W E) ((r.pane w h).trim z.main w d) := by
  refine (S.rect_block W H).split (S.rect_block W D) (S.rect_block W E) sum
    (S.trim W H W D le_rfl (by trop)) (S.trim W H W E le_rfl (by trop))
    (S.length_split W H W D W E ?_)
  rw [area,area,area,sum,Scale.res_add (S.mod_size D) (S.mod_size E),add_mul]
