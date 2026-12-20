/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dialer

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ

variable {ε : ℝˢ} (p : Pace ε) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "μ" => z.main.G.res (Slot.mu (q.slot ε))
local notation "D" => z.main.G.res deskScale.v

local notation "V" => z.main.X (q.slot ε)
local notation "H" => sectionCost z (Slot.mu (q.slot ε))
local notation "cap" => 20 * deskScale.v

namespace Cab
variable {F : Cab z} {G : Gear z.rankR}
local notation "X" => fun v => F.lamp (q.slot ε) (std (G.east v))
local notation "Y" => fun v => F.land (Slot.mu (q.slot ε)) (Param.y v)
local notation "S" => F.move (q.slot ε) ε (std (G.east 0))


include p in
lemma nd_land (b : Param) (A : (V).Flag) (a : A.box (cap)) :
    A.nd (F.land (s).mu b)^2 =ₐ[(e)⁻¹] A.nd (F.lamp s (std b))^2 := by
  have y := F.land_lamp («s»:=s) (by trop only [p.site q]) b
  have u := nd_stable («X»:=A) (by trop only)
    (a.fits (by trop only)) ((F.land_box _ _).fits (by trop only))
    (by rw [Flag.nd_self]; rtrop only) y
  rtrop only [u,p]

lemma Flight.sled (f : F.Flight ε) :
    Swept q wing G e ε (fun v => ((X) v).unitPt)
      (fun v => ((Y) v).unitPt) (S).unitPt := by
  have k := f.swept q G
  refine { k with yt := fun v => AlmostEq.trans ?_ (k.yt v),
                   xy := fun v => AlmostEq.trans ?_ (k.xy v) }
  · exact nd_land f.pace q _ _ ((F.move_box s ε (ns_std _)).mono (by trop only))
  · rw [Arena.Pt.d_comm,Arena.Pt.d_comm _ ((X) v).unitPt]
    exact nd_land f.pace q _ _ ((F.lamp_box s (ns_std _)).mono (by trop only))


include p in
omit [PlaceAPI] in
lemma section_seg (A B : (V).Flag) (a : A.box (cap)) (b : B.box (cap))
    (t : z.main.G.R) (lo : 0 ≤ t) (hi : t ≤ 1) :
    H (A.seg B t.val) ≤ₐ[(e)⁻¹] (1-t)*H A + t*H B := by
  have i := (z.main.sec (s).mu).dg_seg (a.fits (by trop only)) (b.fits (by trop only))
    (u:=t.val) (by rtrop only [lo]) (by rtrop only [hi])
  rw [Scale.res_val] at i
  unfold sectionCost
  rw [← mul_div_assoc, ←mul_div_assoc, ← add_div,mul_neg,mul_neg,←neg_add]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply AlmostLE.mul_right_nonneg
  · rtrop only [i,p]
  · rtrop only [p.site q]
  · -- μ ≍ ε!
    have a : 0 < std q.vol := std_strictMono q.vol_pos
    rw [q.slot_mu p.1]
    rtrop only [p,a]


local notation "λ'" => z.main.G.ofReal G.m / 2

lemma sled (f : F.Flight ε) (h : F.Hoard G G.v ε) (h₀ : F.Hoard G 0 ε)
    (B : (V).Flag) (b : B.box (cap)) :
    Capped (((H ((Y) 0) + (λ') * ((Y) 0).nd ((X) 0)^2) -
      (H B + (λ') * B.nd (S)^2))/(e)^2) (-(G.g * (q.hor/q.vol))) := by
  have w : Regular (s).mu := by trop only [h.pace.site q]
  refine Capped.refineScale («s»:=(e)⁻¹) (by rtrop only [h.pace])
    (by trop only) ((f.sled q (G:=G)).net B.unitPt (H B) ?_)
    (by rw [sub_eq_add_neg, sub_eq_add_neg]; exact ((h₀.rich _ w).add (.refl _)).add (.refl _))
  rintro t ⟨lo,hi⟩
  have a : ((Y) G.v).box (cap) := (F.land_box ..).mono (by trop only)
  have c := a.seg b t.val
  refine (h.keep _ w _ c).trans (.add
    ((section_seg h.pace q _ _ a b t lo hi).trans
      (.add ((h.rich _ w).mul_left_nonneg (sub_nonneg.mpr hi) (by trop only [lo,hi])) (.refl _))) ?_)
  rw [show ((Y) G.v).unitPt.seg B.unitPt t = (((Y) G.v).seg B t.val).unitPt from
    by rw [Flag.unitPt_seg _ _ t.mod,Scale.res_val]]
  exact ((nd_land h.pace q _ _ c).mul_left (by trop only)).le
