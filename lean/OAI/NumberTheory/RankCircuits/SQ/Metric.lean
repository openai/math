/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Proportion
public import OAI.NumberTheory.RankCircuits.SQ.Distribution

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot}
variable [Soundness]

namespace Portrait

variable (hs : s.Good k.f)
variable {X Y : k.space.Flag} {U V : (z.X s).Flag}
variable {a : z.G.R}

section
include hs

theorem dist (h : k.Portrait s X U) : Flag.SameDistribution k.f U X :=
  ⟨by trop, h.fits, h.globalFits, fun t => (h.cut t).unit_dim hs⟩

theorem weave_dist (h : k.Portrait s X U) : Flag.SameDistribution k.f (z.weave s U) X :=
  ⟨by trop, h.fits.map _, h.globalFits, fun t => (h.cut t).unit_weaver hs⟩

theorem nowe_zero (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    (z.weave s U).nowe (z.weave s V) 0 ≤ₐ[z.G.res k.f.v] X.nowe Y 0 := by
  rw [Flag.nowe_zero, Flag.nowe_zero]
  layer t
  by_cases m : k.f.Mod t
  · right
    rw [Station.cut_weave, Station.cut_weave]
    exact ⟨(h.cut t).unit_leak hs (g.cut t), by rtrop only [m]⟩
  · left
    rw [(h.weave_dist hs).left.far m, (g.weave_dist hs).left.far m,
      h.globalFits.far m, g.globalFits.far m]
    simp

theorem nowe_zero_back (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    X.nowe Y 0 ≤ₐ[z.G.res k.f.v] (z.weave s U).nowe (z.weave s V) 0
      + (k.height X + k.height Y) / z.G.res s.nu := by
  unfold height
  rw [Flag.nowe_zero, Flag.nowe_zero]
  layer t
  by_cases m : k.f.Mod t
  · right
    have zero : k.globalSec.d ((0 : k.space.Flag).cut t) = 0 := by
      rw [Flag.cut_zero]
      split
      · rw [Bundle.d_top, k.globalSec_vol]
      · rw [Bundle.d_bot]
    rw [Station.cut_weave, Station.cut_weave, zero, sub_zero, sub_zero]
    exact ⟨(h.cut t).unit_leak_back hs (g.cut t), by rtrop only [m]⟩
  · left
    rw [(h.weave_dist hs).left.far m, (g.weave_dist hs).left.far m,
      h.globalFits.far m, g.globalFits.far m]
    simp

theorem nowe (h : k.Portrait s X U) (g : k.Portrait s Y V) (m : k.f.Mod a.val) :
    (z.weave s U).nowe (z.weave s V) a ≤ₐ[z.G.res k.f.v] X.nowe Y a := by
  have t := (h.shift (mr := a.mod) m).nowe_zero hs g
  rwa [Station.weave_shift, Flag.nowe_shift, Flag.nowe_shift, zero_add, Scale.res_val] at t

theorem nowe_back (h : k.Portrait s X U) (g : k.Portrait s Y V) (m : k.f.Mod a.val) :
    X.nowe Y a ≤ₐ[z.G.res k.f.v] (z.weave s U).nowe (z.weave s V) a
      + (k.height X + k.height Y) / z.G.res s.nu := by
  have t := (h.shift (mr := a.mod) m).nowe_zero_back hs g
  rwa [k.height_shift, Station.weave_shift, Flag.nowe_shift, Flag.nowe_shift,
    zero_add, Scale.res_val] at t

theorem nd₁ (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    (z.weave s U).nd₁ (z.weave s V) ≤ₐ[z.G.res k.f.v] X.nd₁ Y := by
  rw [Flag.nd₁_eq_nowe, Flag.nd₁_eq_nowe]
  trop only [h.nowe_zero hs g, g.nowe_zero hs h]

theorem nd₁_back (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    X.nd₁ Y ≤ₐ[z.G.res k.f.v] (z.weave s U).nd₁ (z.weave s V)
      + 2 * ((k.height X + k.height Y) / z.G.res s.nu) := by
  rw [Flag.nd₁_eq_nowe, Flag.nd₁_eq_nowe]
  have t := g.nowe_zero_back hs h
  rw [add_comm (k.height Y)] at t
  trop only [h.nowe_zero_back hs g, t]

theorem ntail (h : k.Portrait s X U) (g : k.Portrait s Y V) (m : k.f.Mod a.val) :
    (z.weave s U).ntail (z.weave s V) a ≤ₐ[z.G.res k.f.v] X.ntail Y a :=
  Flag.ntail_le_approx (by trop only)
    (h.weave_dist hs).left (g.weave_dist hs).left m (fun _ n _ => h.nowe hs g n)

theorem nd (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    (z.weave s U).nd (z.weave s V) ≤ₐ[z.G.res k.f.v] X.nd Y :=
  Flag.nd_le_approx (by trop only) (h.weave_dist hs).left (g.weave_dist hs).left
    (fun _ m _ => h.nowe hs g m) (fun _ m _ => g.nowe hs h m)

theorem nd_le (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    U.nd V ≤ₐ[z.G.res k.f.v] 2 * X.nd Y := by
  have hw := k.weftOK hs
  xtrop only [h.nd hs g, (hw.nd U V).2, @Station.WeftOK.ratio_two z s,
    (z.weave s U).nd_nonneg (z.weave s V)]

theorem nd₁_le (h : k.Portrait s X U) (g : k.Portrait s Y V) :
    U.nd₁ V ≤ₐ[z.G.res k.f.v] 2 * X.nd₁ Y := by
  have hw := k.weftOK hs
  xtrop only [h.nd₁ hs g, (hw.nd₁ U V).2, @Station.WeftOK.ratio_two z s,
    (z.weave s U).nd₁_nonneg (z.weave s V)]

theorem unique (h : k.Portrait s X U) (g : k.Portrait s X V) : k.f.Tiny (U.nd V).val := by
  rtrop only [h.nd_le hs g, X.nd_self, U.nd_nonneg V]

variable {m : Scale}
variable (h : k.Portrait s X U) (g : k.Portrait s Y V)
variable (le : m ≤ k.f) (low : m.Tiny s.nu⁻¹)
variable (x : m.Mod (k.height X)) (y : m.Mod (k.height Y))
include h g le low x y

theorem nowe_low (ma : k.f.Mod a.val) :
    (z.weave s U).nowe (z.weave s V) a =ₐ[z.G.res m.v] X.nowe Y a := by
  have t : ((k.height X + k.height Y) / z.G.res s.nu) ≺ₐ[z.G.res m.v] 1 := by
    open scoped Foam in foam only [le, hs]
    trop only [x, y, low]
  have v : z.G.res m.v ≼ₐ[z.G.res k.f.v] 1 := by rtrop only [le]
  trop only [h.nowe hs g ma, h.nowe_back hs g ma, v, t]

theorem nd₁_low :
    (z.weave s U).nd₁ (z.weave s V) =ₐ[z.G.res m.v] X.nd₁ Y := by
  rw [Flag.nd₁_eq_nowe, Flag.nd₁_eq_nowe]
  have mz : k.f.Mod (0:z.G.R).val := by rtrop only
  trop only [h.nowe_low hs g le low x y mz, g.nowe_low hs h le low y x mz]

theorem nd_low (fx : X.Fits m) (fy : Y.Fits m) :
    (z.weave s U).nd (z.weave s V) =ₐ[z.G.res m.v] X.nd Y :=
  AlmostLE.antisymm
    (by rtrop only [h.nd hs g, le])
    (Flag.nd_le_approx (by trop only [le]) fx fy
      (fun _ ma _ => (h.nowe_low hs g le low x y (ma.mono le)).symm.le)
      (fun _ ma _ => (g.nowe_low hs h le low y x (ma.mono le)).symm.le))

end
end Portrait

end OAI.NumberTheory.RankCircuits.SQ.Setup
