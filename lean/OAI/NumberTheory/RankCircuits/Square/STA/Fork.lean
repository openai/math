/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.RadSize
public import OAI.NumberTheory.RankCircuits.Square.STA.Halves

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Fork

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC}
  {X Y Z : C.Obj} {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {D : X ⟶ₕ X}

structure Shows (k : X ⟶ₕ (Y ×ₕ Z)) (D : X ⟶ₕ X) : Prop where
  bij : k.Bijective
  left : k.comp D = ((Hom.id _).prod 0).comp k

theorem combine (bf : f.Surjective) (bg : g.Surjective)
    (kf : f.ker = D.ker) (kg : g.ker = (Hom.id _ - D).ker)
    (cf : f.comp D = f) (cg : g.comp D = 0) :
    Shows (f.pair g) D := by
  have ef {o} (x : X.El o) : f (D x) = f x := by simpa using Hom.congr cf x
  have eg {o} (x : X.El o) : g (D x) = 0 := by simpa using Hom.congr cg x
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro o x y h
    have h0 : (f.pair g) (x-y) = 0 := by simp only [Hom.apply_sub,h,sub_self]
    have a : x-y ∈ₕ f.ker := by
      rw [Hom.mem_ker]
      simpa using congrArg (fun v => v.fst) h0
    have b : x-y ∈ₕ g.ker := by
      rw [Hom.mem_ker]
      simpa using congrArg (fun v => v.snd) h0
    rw [kf,Hom.mem_ker] at a
    rw [kg,Hom.mem_ker,Hom.sub_apply,a,sub_zero,Hom.id_apply,sub_eq_zero] at b
    exact b
  · intro o z
    obtain ⟨x,hx⟩ := bf z.fst
    obtain ⟨y,hy⟩ := bg z.snd
    refine ⟨D x + (y-D y),?_⟩
    ext <;> simp [ef,eg,hx,hy]
  · ext <;> simp [ef,eg]

variable {s l r : Slot} {c : ℝˢ}

theorem radial {P : RadialView X} {L : RadialView Y} {R : RadialView Z}
    (h : s.Halves c l r)
    (hp : P.On s.a s.b) (hl : L.On l.a l.b) (hr : R.On r.a r.b)
    (bf : f.Surjective) (bg : g.Surjective)
    (kf : f.ker = (P.slice l.a l.b).ker)
    (kg : g.ker = (P.slice r.a r.b).ker)
    (cf : f.comp (P c) = (L c).comp f)
    (cg : g.comp (P c) = (R c).comp g) :
    Shows (f.pair g) (P c) := by
  rw [h.la,h.lb,hp.slice_left] at kf
  rw [h.ra,h.rb,RadialView.slice,hp.right] at kg
  refine combine bf bg kf kg ?_ ?_
  · rw [cf,hl.of_ge h.lb.le,Hom.id_comp]
  · rw [cg,hr.of_le h.ra.ge]; ext; simp

end Fork


open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

variable {l r : Slot} {c : ℝˢ}

theorem fork (hs : z.Live s) (h : s.Halves c l r) :
    Fork.Shows ((z.res s l).pair (z.res s r)) (z.rad s c) :=
  Fork.radial h
    (z.rad_sized hs).toOn (z.rad_sized (hs.mono h.left)).toOn (z.rad_sized (hs.mono h.right)).toOn
    (z.res_surj hs h.left) (z.res_surj hs h.right)
    (z.ker_res hs h.left h.lt) (z.ker_res hs h.right h.rt)
    (z.res_rad hs h.left _) (z.res_rad hs h.right _)

theorem forkY (hs : z.Live s) (h : s.Halves c l r)
    (hp : z.Has p) {m} (hm : z.Valid m) :
    Fork.Shows ((z.resY s l p m).pair (z.resY s r p m)) (z.radY s p m c) :=
  Fork.radial h (z.radY_on hs hp hm)
    (z.radY_on (hs.mono h.left) hp hm) (z.radY_on (hs.mono h.right) hp hm)
    (z.resY_surj_thick hs h.left hp hm h.lt) (z.resY_surj_thick hs h.right hp hm h.rt)
    (z.ker_resY hs h.left hp hm h.lt) (z.ker_resY hs h.right hp hm h.rt)
    (z.resY_radY hs h.left hp hm _) (z.resY_radY hs h.right hp hm _)

theorem slot_spec_rad (hs : z.Live s) (hp : z.Has p) (x y : ℝˢ)
    (hm : z.Valid (M p)) (c : ℝˢ) :
    (z.slot s x M).Spec (z.slot s y M) p (z.rad s c) (z.radY s p (M p) c) := by
  rcases le_or_gt c s.a with h|a
  · rw [(z.rad_sized hs).of_le h,(z.radY_on hs hp hm).of_le h]
    exact spec_zero _ _ hp
  rcases le_or_gt s.b c with h|b
  · rw [(z.rad_sized hs).of_ge h,(z.radY_on hs hp hm).of_ge h]
    exact z.slot_spec_id hs hp x y hm
  obtain ⟨l,r,h⟩ := Slot.exists_halves a b
  have f (w) := (z.slot_spec_res hs h.left hp w 0 hm).pair (z.slot_spec_res hs h.right hp w 0 hm)
  have j := z.forkY hs h hp hm
  apply (f y).via_mono j.bij.1
  rw [(z.fork hs h).left,j.left]
  exact ((spec_id (z.slot l 0 M) hp).prod (spec_zero (z.slot r 0 M) (z.slot r 0 M) hp)).comp (f x)

theorem home_spec_rad (hs : z.Live s) (hp : z.Has p)
    {m} (hm : z.Valid m) (c : ℝˢ) :
    (z.home s m).Spec (z.home s m) p (z.rad s c) (z.radY s p m c) :=
  z.slot_spec_rad (M := .const m) hs hp 0 0 hm c

end Station
end OAI.NumberTheory.RankCircuits.Square
