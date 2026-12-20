/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Canvas
public import OAI.NumberTheory.RankCircuits.Tally.Foam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes Foam

variable {z : Station} (k : Setup z) {s : Slot}

theorem unit_space : k.space.volumeUnit = z.G.res k.len := by
  rw [k.space.volumeUnit_eq (by rtrop only [k.dim_space]), k.dim_space]

theorem weftOK (hs : s.Good k.f) : z.WeftOK s := z.weftOK (by trop only [hs])

theorem unit_slot (hs : s.Good k.f) : (z.X s).volumeUnit = z.G.res s.mu := by
  rw [(k.weftOK hs).unit_X]
  exact z.dim_X (k.weftOK hs).1

variable (hs : s.Good k.f)
include hs

theorem weft_normalize (x : z.G.R)
    (m : k.f.Mod (x / (z.weft s).volumeUnit).val) :
    s.nu * (x / (z.weft s).volumeUnit).val =ₐ[k.f.v] (z.weftRate s * x).val := by
  have q : (z.weftRate s * (z.weft s).volumeUnit).val =ₐ[k.f.v] s.nu := by
    rw [(k.weftOK hs).unit_weft]
    rtrop only [(k.weftOK hs).1.weft_dim]
  have t : z.weftRate s * x = z.weftRate s * (z.weft s).volumeUnit *
      (x / (z.weft s).volumeUnit) := by
    field_simp [(z.weft s).volumeUnit_pos.ne']
  rw [t]
  xrtrop only [q, m]

theorem weaver_ratio (U : (z.X s).Sub) :
    ((z.weaver s U).dim).val / (z.weft s).volumeUnit.val
      =ₐ[k.f.v] ((z.rad s).hl s U).val / s.nu := by
  have n := k.weft_normalize hs (z.weaver s U).dim (by
    xrtrop only [(z.weft s).volumeUnit_pos, (z.weft s).dim_le_volumeUnit])
  rw [z.weaver_dim (k.weftOK hs).1, Scale.R.val_div] at n
  xtrop only [hs, n]

theorem weaver_leak_ratio (U V : (z.X s).Sub) :
    ((z.weaver s U).leak (z.weaver s V)).val / (z.weft s).volumeUnit.val
      =ₐ[k.f.v] (((z.rad s).hl s (U ⊔ V)).val - (z.rad s).hl s V) / s.nu := by
  have n := k.weft_normalize hs ((z.weaver s U).leak (z.weaver s V)) (by
    xrtrop only [(z.weft s).volumeUnit_pos, (z.weft s).dim_le_volumeUnit])
  rw [z.weaver_leak (k.weftOK hs).1, Scale.R.val_div] at n
  xrtrop only [hs, n]

variable {k} [Soundness]

namespace Depicts

variable {X Y : k.space.Sub} {U V : (z.X s).Sub}

theorem unit_dim (h : k.Depicts s X U) :
    U.dim / (z.X s).volumeUnit =ₐ[z.G.res k.f.v] X.dim / k.space.volumeUnit := by
  rw [k.unit_slot hs, k.unit_space]
  foam only [hs]
  exact h.dim hs

theorem unit_weaver (h : k.Depicts s X U) :
    (z.weaver s U).dim / (z.weft s).volumeUnit =ₐ[z.G.res k.f.v] X.dim / k.space.volumeUnit := by
  rw [k.unit_space]
  foam only [((z.weft s).volumeUnit⁻¹).mod]
  trop -triggers only [h.hl hs, k.weaver_ratio hs U]

theorem unit_leak (h : k.Depicts s X U) (g : k.Depicts s Y V) :
    (z.weaver s U).leak (z.weaver s V) / (z.weft s).volumeUnit
      ≤ₐ[z.G.res k.f.v] X.leak Y / k.space.volumeUnit := by
  rw [k.unit_space]
  foam only [((z.weft s).volumeUnit⁻¹).mod]
  trop -triggers only [h.hl_leak hs g, k.weaver_leak_ratio hs U V]

theorem unit_leak_back (h : k.Depicts s X U) (g : k.Depicts s Y V) :
    X.leak Y / k.space.volumeUnit ≤ₐ[z.G.res k.f.v]
      (z.weaver s U).leak (z.weaver s V) / (z.weft s).volumeUnit +
      (-k.globalSec.d X / z.G.res k.len + -k.globalSec.d Y / z.G.res k.len) / z.G.res s.nu := by
  rw [k.unit_space]
  foam only [hs, ((z.weft s).volumeUnit⁻¹).mod]
  xtrop only [hs, h.hl_leak_back hs g, k.weaver_leak_ratio hs U V]

end Depicts

end OAI.NumberTheory.RankCircuits.SQ.Setup
