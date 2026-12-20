/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.ExchangeCost
public import OAI.NumberTheory.RankCircuits.WFlags.Transit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096


namespace SQ.Setup

open Curve
open scoped Square.CastFees

variable {z : Station} (k : SQ.Setup z) {s : Slot}

theorem baseToSec (h : s.Mod z.u) :
    (z.slot s 0 k.base).Budget z.u (z.sec s.mu) (Hom.id _) (k.tax s) := by
  have l : z.Live s := by trop
  have i := k.bill_canon l (x:=0) (by trop)
  have j := z.slot_width h (x:=0) (y:=s.mu) (by trop) (by trop) z.worn_canon (by trop)
  have e := (z.slot_critical h).comp (j.comp i)
  rw [k.tax_add]
  rw [add_comm]
  simpa only [add_zero,Hom.comp_id] using e

theorem tax_joint (s : Slot) : s.mu * s.nu ≤ 2*k.tax s := by
  have m : s.mu ≤ s.t := mul_le_of_le_one_right s.t_pos.le s.ell_lt.le
  have b : s.self ≤ k.tax s := le_mul_of_one_le_left s.self_pos.le k.K_bounds.1
  trop only [mul_le_mul_of_nonneg_right m s.nu_pos.le,s.self_bounds.1,b]

theorem secToBase (h : s.Mod z.u) :
    (z.sec s.mu).Budget z.u (z.slot s 0 k.base) (Hom.id _) (3*k.tax s) := by
  apply (k.baseToSec h).reverse.relax
  rw [z.sec_vol]
  rtrop only [k.tax_joint s,k.base_vol_lower (s:=s) (x:=0) (by trop) (by trop), (show z.u < z.G by trop)]


variable {b : ℝˢ} {X Y : (z.X s).Flag}

private theorem soften {x y u : z.G.R} {r : ℝˢ} (mod : k.f.Mod b) (pos : 0 ≤ b)
    (p : x ≤ₐ[z.G.res z.roof.h.v] z.G.res b * (y+u))
    (q : y ≤ₐ[z.u.v] r) (s : u ≤ₐ[z.u.v] 3*r) :
    x ≤ₐ[k.f.v] b * (4*r) := by
  have e : (z.G.res b:ℝˢ)*(y+u) =ₐ[z.G.v] b*(y+u) := by
    apply AlmostEq.mul_right <;> rtrop
  have v : (y : ℝˢ)+u ≤ₐ[k.f.v] 4*r := by trop
  refine AlmostLE.trans ?_ (v.mul_left_nonneg pos mod)
  rtrop

theorem dg_sec_delta (h : s.Good k.f) (pos : 0 < b) (mod : k.f.Mod b)
    (fit : X.Fits k.f) (close : Y.Nudged X b) :
    |((z.sec s.mu).dg Y - (z.sec s.mu).dg X) -
     ((z.slot s 0 k.base).dg Y - (z.slot s 0 k.base).dg X)| ≤ₐ[k.f.v] b * (4*k.tax s) := by
  have i := (z.slot s 0 k.base).dg_relative (z.sec s.mu)
    (fit.up (by trop)) close (Iso.refl _) pos (by trop)
  rw [Iso.move_refl,Iso.move_refl] at i
  have a : s.Mod z.u := by trop
  rw [Iso.symm_refl] at i
  have j := soften k mod pos.le i (k.baseToSec a).pole (k.secToBase a).pole
  simp only [Scale.R.val_abs, Scale.R.val_sub] at j
  exact j


theorem dg_sec_base (h : s.Good k.f) (pos : 0 < b) (mod : k.f.Mod b)
    (box : X.box b) :
    |(z.sec s.mu).dg X - (z.slot s 0 k.base).dg X| ≤ₐ[k.f.v] b * (4*k.tax s) := by
  have n : X.Nudged 0 b := by
    constructor <;> intro t <;> rw [Flag.cut_zero]
    · split
      · exact le_top
      · rw [box.high (by trop)]
    · split
      · rw [box.low (by trop)]
      · exact bot_le
  simpa only [Bundle.dg_zero,Scale.R.val_zero,sub_zero] using
    k.dg_sec_delta h pos mod Flag.fits_zero n

/-- A section priced reference crosses to body by strong transfer. -/
structure Receipt (X : (z.X s).Flag) : Prop where
  good : s.Good k.f
  fits : X.Fits k.f
  billed : k.f.Mod ((k.body s 0).dg X)
  exact : (k.body s 0).dg X =ₐ[k.f.v] (z.slot s 0 k.base).dg X

variable {k}

namespace Receipt
theorem bound (r : k.Receipt X) (pos : 0 < b) (mod : k.f.Mod b) (box : X.box b) :
    |(z.sec s.mu).dg X - (k.body s 0).dg X| ≤ₐ[k.f.v] b * (4*k.tax s) := by
  trop -triggers only [r.exact,k.dg_sec_base r.good pos mod box]

variable [Passage] [PassagePlus]


theorem issue (h : s.Good k.f) (pos : 0 < b) (mod : k.f.Mod b) (box : X.box b)
    (stable : ∀ t, z.Stable s k.Ω (X.cut t))
    (cost : k.f.Mod ((z.sec s.mu).dg X)) : k.Receipt X := by
  have t : k.f.Mod (b * (4*k.tax s)) := by trop only [mod,h]
  have m : k.f.Mod ((z.slot s 0 k.base).dg X) := by
    trop -triggers only [cost,t,k.dg_sec_base h pos mod box]
  have f := box.fits mod
  have e := k.dg_of_stable h k.f.mod_zero f stable m
  exact ⟨h,f,by trop -triggers only [m,e],e⟩

theorem delta (r : k.Receipt X) (pos : 0 < b) (mod : k.f.Mod b) (n : Y.Nudged X b)
    (paid : k.f.Mod ((k.body s 0).dg Y)) :
    (k.body s 0).dg Y - (k.body s 0).dg X ≤ₐ[k.f.v]
      (z.sec s.mu).dg Y - (z.sec s.mu).dg X + b * (4*k.tax s) := by
  have fit : Y.Fits k.f :=
    let ⟨_,m,x⟩ := r.fits; (n.box x).fits (m.add mod)
  trop -triggers only [k.dg_body_le r.good k.f.mod_zero fit paid, r.exact,
    k.dg_sec_delta r.good pos mod r.fits n]


end Receipt

lemma sec_floor (X : (z.V b).Flag) : (z.sec b).dg X ≤ 0 := by
  layer t
  simp; split <;> simp [Bundle.d_top,z.sec_vol,z.sec_upper]

variable [Passage] [PassagePlus]

theorem body_floor (h : s.Good k.f) (pos : 0 < b) (mod : k.f.Mod b) (box : X.box b) :
    (k.body s 0).dg X ≤ₐ[k.f.v] b * (4*k.tax s) := by
  by_cases p : (k.body s 0).dg X ≤ 0
  · have : ((k.body s 0).dg X:ℝˢ) ≤ 0 := p
    trop only [this,pos]
  have a : k.f.Mod ((k.body s 0).dg X) := by
    have i := (k.ceiling_body le_rfl h k.f.mod_zero).mod_lift_pos (box.fits mod)
    unfold Bundle.dg at p
    rwa [max_eq_left (not_le.mp p).le] at i
  have t : ((z.sec s.mu).dg X : ℝˢ) ≤ 0 := sec_floor X
  trop -triggers only [t,k.dg_body_le h k.f.mod_zero (box.fits mod) a,k.dg_sec_base h pos mod box]
