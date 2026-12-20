/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Scalar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

namespace Setup.Sail

open scoped HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs

theorem density {Z U} (u : k.Depicts s Z U) {a b} (c : s.Cell a b) :
    ((z.rad s).dimMass U a b =ₐ[k.f.v] (Z.dim.val / k.len) * s.muOn a b) ∧
    ((z.rad s).hlMass s U a b =ₐ[k.f.v] (Z.dim.val / k.len) * s.nuOn a b) := by
  obtain ⟨split,fits⟩ := hs.smooth k.f.mod_zero (hs.paid u.paid)
  have h {x y} (d : s.Cell x y) :
      (z.rad s).hl s (((z.rad s).slice x y).image U) =ₐ[k.f.v] (Z.dim.val / k.len) * s.nuOn x y := by
    xtrop -triggers only [fits d,hs.kettle_density u d]
  refine ⟨?_,h c⟩
  let p := Z.dim / z.G.res k.len
  have p0 : 0 ≤ p := div_nonneg Z.dim_nonneg (by xrtrop only)
  have ep : p.val =ₐ[z.G.v] Z.dim.val / k.len := by unfold p; xrtrop only
  have mp : k.f.Mod p := by xrtrop only [ep,Z.dim_le]
  have h' {x y} (d : s.Cell x y) :
      (z.rad s).hl s (((z.rad s).slice x y).image U) =ₐ[k.f.v] p.val * s.nuOn x y := by
    xtrop only [h d,ep,hs,d]
  have d := (split.proportional hs.on (by xtrop only [hs]) (hs.mod_dim U) p p0 mp).mpr h' c
  unfold RadialView.dimMass
  xtrop only [d,ep,hs,c]

theorem carrier : k.Carrier s where
  wheel := ⟨wheel k s, fun _ => rfl⟩
  command_scalar := command_scalar k s
  read_top := hs.read_top
  invariant h := hs.invariant k.f.mod_zero (hs.paid h)
  read_dim h := (hs.paid h).dim
  cost_gap h := (hs.paid h).gap
  scan_top := scan_top k s
  scan_dim := hs.scan_dim
  scan_spin h d := Sub.leAt_eye.mpr (hs.still_scan h d)
  density := hs.density

end Setup.Sail

/-- The single-cut transfer seam is closed. -/
theorem soundness : Soundness where
  carrier k _ hs := Setup.Sail.carrier (k := k) hs
  forward k _ hs _ hx _ ha := by
    have t := Setup.Sail.trim (k := k) hs hx ha
    exact ⟨t.le,Setup.Sail.stable (k := k) hs hx t⟩
  strong k _ hs _ _ _ hu ha := Setup.Sail.strong (k := k) hs hu ha

end OAI.NumberTheory.RankCircuits.SQ
