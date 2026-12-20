/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.RadSize

public import OAI.NumberTheory.RankCircuits.SQ.Optics

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot}
variable [Soundness]

variable {U V : (z.X s).Sub} {X Y : k.space.Sub}

namespace Depicts

variable (hs : s.Good k.f)
include hs

theorem density (hu : k.Depicts s X U) {x y} (c : s.Cell x y) :
    (((z.rad s).dimMass U x y).val =ₐ[k.f.v] (X.dim.val / k.len) * s.muOn x y) ∧
    (((z.rad s).hlMass s U x y).val =ₐ[k.f.v] (X.dim.val / k.len) * s.nuOn x y) :=
  (k.car hs).density hu c

theorem dim (hu : k.Depicts s X U) :
    U.dim.val / s.mu =ₐ[k.f.v] X.dim.val / k.len := by
  have live : z.Live s := by trop
  have h := (hu.density hs s.full).1
  rw [(z.rad_sized live).dimMass_full,s.muOn_full] at h
  xtrop only [h,hs]

theorem hl (hu : k.Depicts s X U) :
    ((z.rad s).hl s U).val / s.nu =ₐ[k.f.v] X.dim.val / k.len := by
  have live : z.Live s := by trop
  have h := (hu.density hs s.full).2
  rw [(z.rad_sized live).hlMass_full,s.nuOn_full] at h
  xtrop only [h,hs]

omit [Soundness] hs in
theorem scan_leak_gap (hu : k.Depicts s X U) (hv : k.Depicts s Y V) :
    ((k.scan s X).leak (k.scan s Y)).val / k.len
      =ₐ[k.f.v] ((k.read s U).leak (k.read s V)).val / k.len := by
  have u := hu.gap_len
  have v := hv.gap_len
  unfold Sub.delta at u v
  generalize k.scan s X = a, k.scan s Y = b, k.read s U = c, k.read s V = d at *
  xrtrop only [u,v,a.leak_triangle c b,c.leak_triangle d b,
    c.leak_triangle a d,a.leak_triangle b d]

theorem hl_leak_eq (hu : k.Depicts s X U) (hv : k.Depicts s Y V) :
    (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V)
      =ₐ[k.f.v] ((k.scan s X).leak (k.scan s Y)).val / k.len := by
  xtrop -triggers only [hu.scan_leak_gap hv,hu.paid.read_leak hs hv.paid]

/-- Normalized leakage contraction. -/
theorem hl_leak (hu : k.Depicts s X U) (hv : k.Depicts s Y V) :
    (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V) / s.nu
      ≤ₐ[k.f.v] (X.leak Y).val / k.len := by
  xtrop only [hu.hl_leak_eq hs hv, k.scan_leak hs hu.fixed hv.fixed, hs]

/-- Reverse, paying for it in degrees. -/
theorem hl_leak_back (hu : k.Depicts s X U) (hv : k.Depicts s Y V) :
    (X.leak Y).val / k.len * s.nu ≤ₐ[k.f.v]
    (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V)
      - (k.globalSec.d X).val / k.len - (k.globalSec.d Y).val / k.len := by
  xtrop only [hu.hl_leak_eq hs hv, k.scan_leak_back hs hu.fixed hv.fixed]

theorem leak (hu : k.Depicts s X U) (hv : k.Depicts s Y V) :
    (U.leak V).val / s.mu ≤ₐ[k.f.v] 2 * ((X.leak Y).val / k.len) := by
  have live : z.Live s := by trop
  have d := (z.rad_sized live).hl_slope_lower (by trop) (le_sup_right (a := U) (b := V))
  rw [← Sub.leak_eq] at d
  have r : (U.leak V).val / s.b ≤ₐ[k.f.v]
      (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V) := by
    xrtrop only [d,hs,z.dim_X live]
  have b : s.b * s.nu ≤ 2 * s.mu := by xtrop only []
  let x := (X.leak Y).val / k.len
  have p : 0 ≤ x := by unfold x; xrtrop only []
  have h := hu.hl_leak hs hv
  change _ ≤ₐ[_] x at h
  change _ ≤ₐ[_] 2*x
  have v : (U.leak V).val ≤ₐ[k.f.v] (s.b * s.nu) * x := by xtrop only [r,h,hs]
  xtrop only [v,p,b,hs]

/-- Uniqueness. -/
theorem unique (hu : k.Depicts s X U) (hv : k.Depicts s X V) :
    U ≡ₐ[k.f] V := by
  have u := hu.leak hs hv
  have v := hv.leak hs hu
  rw [Sub.leak_self] at u v
  rw [EqAt,Sub.leAt_eye,Sub.leAt_eye]
  xrtrop only [u,v,hs]

end Depicts

end OAI.NumberTheory.RankCircuits.SQ.Setup
