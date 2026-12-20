/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Register

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag} {k : ℝˢ}

lemma Nudged.endpoint (n : X.Nudged Y k) (v : V.unitView.mass = 1) (m : G.Mod k) :
    X.nowe Y (G.res k) = G.res k + (X.ntr - Y.ntr) := by
  rw [nowe_eq,owe_eq X Y m, over_eq,sup_eq_left.mpr n.symm.le_shift,ntr_eq,ntr_eq]

  rw [mass_unitView] at v
  rw [tr_shift,sub_div,add_div,mul_div_assoc,v]; ring

lemma nowe_zero_eq (m : G.Mod k) :
    X.nowe 0 (G.res k) = (X.shift k m ⊔ 0).ntr := by
  rw [nowe_eq, owe_eq X _ m, over_eq,ntr_eq,tr_zero,sub_zero]

lemma Close.shift0 (c : X.Close 0) (f : k ≼ 1) :
    (X.shift k).Close 0 := by
  obtain ⟨_,_,_,n⟩ := c
  have h : ((0 : V.Flag).shift k).Nudged 0 |k| := by
    rw [zero_shift]
    apply Nudged.of_bracket (mk := by trop) <;>
      rw [zero_shift]
    · apply const_mono; trop
    · apply const_mono; trop
  exact ((n.shift k).trans h).close (by trop)

lemma Close.sup_zero (c : X.Close 0) : (X ⊔ 0).Close 0 := by
  obtain ⟨_,_,_,n⟩ := c
  simpa using (n.sup ((Nudged.refl (0 : V.Flag)).mono (by trop))).close (by trop)

end HX.Obj.Flag

namespace HX.CutMap

lemma map_sup_zero {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}
    (f : CutMap V W) (X : V.Flag) : f.map (X ⊔ 0) = f.map X ⊔ 0 := by
  ext1 t
  simp only [cut_map,Flag.cut_sup,Flag.cut_zero]
  split <;> simp

end HX.CutMap

open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p


variable {X Y : (z.main.X s).Flag}

lemma Still.zero : Still z s (0 : (z.main.X s).Flag) where
  fits := Flag.fits_zero
  travels f _ := by
    rw [Flag.leak_eq_zero]
    · rtrop only
    · intro t; rw [Flag.cut_zero]; split <;> simp

lemma Still.union (x : Still z s X) (y : Still z s Y) :
    Still z s (X ⊔ Y) where
  fits := x.fits.sup y.fits
  travels f h := by
    rtrop only [x.travels f h,y.travels f h,
      Flag.leak_sup_shared (X := X) (Y := Y) f, (X ⊔ Y).leak_nonneg f (X ⊔ Y)]

namespace Shot

variable (h : Shot z s p)
include h

lemma zero : heat 0 = 0 := by rw [h.lens_eq,CutMap.map_zero]
lemma shift (X : (z.main.X s).Flag) (c m) :
    heat (X.shift c m) = (heat X).shift c m := by rw [h.lens_eq,CutMap.map_shift]

lemma scale (X : (z.main.X s).Flag) (c m) :
    heat (X.scale c m) = (heat X).scale c m := by rw [h.lens_eq,CutMap.map_scale]

lemma box {c} (b : X.box c) : (heat X).box c := by rw [h.lens_eq]; exact b.map _


lemma trace_gap (x : Still z s X) (y : Still z s Y) (c : X.Close Y) :
    (heat X).ntr - (heat Y).ntr =ₐ[2] X.ntr - Y.ntr := by
  obtain ⟨k,_,f,n⟩ := c
  have m : pin.Mod (z.main.G.res k) := by rtrop only [f]
  have u := h.owe x y _ m
  have v := h.owe y x _ m
  have i : (heat X).Nudged (heat Y) k := by rw [h.lens_eq]; exact n.map _
  rw [n.endpoint (h.ready.mass z) (by trop only [f]),
    i.endpoint h.mass (by trop only [f])] at u
  rw [n.symm.endpoint (h.ready.mass z) (by trop only [f]),
    i.symm.endpoint h.mass (by trop only [f])] at v
  xtrop -triggers only [u,v,h.ready.band z,X.abs_ntr_sub_le_nd₁ Y,n.nd₁,
    show z.main.G.res k ≼ 1 from by rtrop only [f],(by rtrop only : 2 ≤ γ)]

lemma trace (x : Still z s X) (c : X.Close 0) :
    (heat X).ntr =ₐ[2] X.ntr := by
  have t := h.trace_gap x Still.zero c
  rwa [h.zero,Flag.ntr_zero,Flag.ntr_zero,sub_zero,sub_zero] at t


private lemma tags (x : Still z s X) (c : X.Close 0)
    {t : z.main.G.R} (f : t ≼ 1) :
    (heat X).nowe 0 t =ₐ[2] X.nowe 0 t := by
  have m : (t : ℝˢ) ≼ 1 := by rtrop only [f]
  have e := h.trace ((x.shift (by trop only [m])).union Still.zero)
    (c.shift0 m).sup_zero
  rw [h.lens_eq,CutMap.map_sup_zero,←h.lens_eq,h.shift] at e
  rw [←Scale.res_val t, Flag.nowe_zero_eq t.mod,Flag.nowe_zero_eq t.mod]
  exact e

private lemma tags_rev (x : Still z s X) (c : X.Close 0)
    {t : z.main.G.R} (f : t ≼ 1) :
    Flag.nowe 0 (heat X) t =ₐ[2] Flag.nowe 0 X t := by
  have a := Arena.Pt.owe_neg (Flag.unitPt 0) X.unitPt t
  have b := Arena.Pt.owe_neg (Flag.unitPt 0) (heat X).unitPt t
  rw [h.ready.mass z] at a
  rw [h.mass] at b
  trop -triggers only [h.tags x c (show -t ≼ 1 from by trop only [f]),h.trace x c,a,b,
    Flag.ntr_zero (V := z.main.X s), Flag.ntr_zero (V := Film z s p)]

lemma self (x : Still z s X) (c : X.Close 0) :
    (heat X).nnorm ^ 2 =ₐ[2] X.nnorm ^ 2 := by

  rw [←Flag.nd_zero, ←Flag.nd_zero]
  apply AlmostLE.antisymm
  · have e := h.sq x Still.zero c.nd; rwa [h.zero] at e
  · rw [show (2:z.main.G.R) = z.main.G.res (⊥:Scale).v from by rtrop only]
    rw [←one_mul (X.nd _ ^ 2), ←one_mul ((heat X).nd _ ^ 2)]
    refine Flag.nd_sq_le_approx bot_le (c.fits Flag.fits_zero) Flag.fits_zero
      zero_le_one zero_le_one ?_ ?_
    · intro t m _
      rtrop only [h.tags x c (t := t) (by rtrop only [m])]
    · intro t m _
      rtrop only [h.tags_rev x c (t := t) (by rtrop only [m])]
