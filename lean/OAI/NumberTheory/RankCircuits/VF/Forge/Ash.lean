/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Kindled

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

theorem clean_cut_bound {U} (h : z.vf.Clean spark U) :
    |((z.vf.globalSec.d U) / z.main.G.res z.vf.len).val| ≤ 2 * spark := by
  have b := h.bound ⊥
  rw [Square.Curve.Bundle.d_bot] at b
  xrtrop only [b,z.vf.globalSec_upper U,z.vf.dim_space]

theorem Kindled.height_mod (h : Kindled X Z) : gS.Mod (z.vf.height Z).val := by
  unfold SQ.Setup.height Square.Curve.Bundle.dg
  rw [neg_div,← Flag.lift_div _ _ _]
  have m : gS.Mod spark := by xtrop
  have t := (h.box.fits gS_cap).mod_lift
    (fun U => z.vf.globalSec.d U / z.main.G.res z.vf.len)
    (fun i => by trop -triggers only [clean_cut_bound (h.clean.cut i),m])
  rtrop -triggers only [t]

/-- Stored approximation at a low slot. -/
def Ash (s : Slot) (Y : Snow z s) (Z : Core z) :=
  ∃ T, z.vf.Portrait s Z T ∧ T.Hazy mist Y

variable [SQ.Soundness]

theorem Kindled.glue {F Z'} (h : Kindled X Z) (h' : Kindled X Z')
    (l : Low s) (a : Ash s F Z) (a' : Ash s F Z') :
    Z.Hazy mist Z' := by
  obtain ⟨U,p,m⟩ := a
  obtain ⟨V,q,n⟩ := a'
  have f := (z.lReg l).slot_f
  change s.Good _ at f
  have t := p.nd_low f q ((gS_pin.le).trans (pin_f z)) (by xtrop only [l])
    h.height_mod h'.height_mod (h.box.fits gS_cap) (h'.box.fits gS_cap)
  have w := (z.vf.weftOK f).nd U V
  rtrop -triggers only [t,w.1,@Station.WeftOK.ratio_two z.main s,U.nd_nonneg V,
    Z.nd_nonneg Z',m.trans n.symm,edge_v (gS_G z),mist_gS]

theorem ash_forward {F Z' T} (l : Low s) (h : Z.Hazy mist Z')
    (p : z.vf.Portrait s Z T) (a : Ash s F Z') : F.Hazy mist T := by
  obtain ⟨U,q,m⟩ := a
  refine (Flag.Hazy.trans ?_ m).symm
  rtrop -triggers only [p.nd_le (s:=s) (z.lReg l).slot_f q,h,edge_v (f_G z),
    T.nd_nonneg U,mist_gust,gust_f z]

variable [SQ.Tight]

theorem Run.ash (r : Run p X Y Z R T) (u : dial.Pick) (i) :
    Ash (p.L i) (Y i) (Z.round u) :=
  ⟨_,round_portrait (r.response.portraitL i) r.response.box (r.response.boxL i) u,
    (dial_hazy (r.response.boxL i) u).symm.trans (r.low_hazy i)⟩

end OAI.NumberTheory.RankCircuits.VF.Forge
