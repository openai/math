/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.RadSize
public import OAI.NumberTheory.RankCircuits.Weave.Weft
public import OAI.NumberTheory.RankCircuits.Lens.Horizontal
public import OAI.NumberTheory.RankCircuits.Rectangle.ColdPage
public import OAI.NumberTheory.RankCircuits.Lens.VLShape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

open RateGrid
open HX.Obj

/-- Horizontal unit per unit of length of the weft. -/
def weftRate (z : Station) (s : Slot) : z.G.R := s.hrate z.G / N z.G

@[legal] theorem legal_weftRate (z : Station) : Legal z.weftRate := by
  unfold weftRate; legal

theorem weftRate_pos {z : Station} {s : Slot} (hs : z.Live s) : 0 < z.weftRate s := by
  rw [weftRate,hs.inRange.hrate]
  rtrop

variable (z : Station) {s : Slot}

theorem dim_weftProj (i : Index z.G) (U : (z.X s).Sub) :
    ((z.weftProj s i).image U).dim = ((z.weftCut s i).image U).dim := by
  have e {Y : z.C.Obj} (f : z.X s ⟶ₕ Y) :
      (f.image U).dim = U.leak f.ker := by
    rw [← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
  rw [e,e,weftProj,Sub.proj_ker]

variable (hs : z.Live s)
include hs

theorem weaver_dim (U : (z.X s).Sub) :
    z.weftRate s * (z.weaver s U).dim = (z.rad s).hl s U := by
  rw [(z.rad_sized hs).hl_sum,weaver_eq]
  unfold weft
  rw [Sub.dim_pi (fun i => (z.weftProj s i).image U)]
  simp only [z.dim_weftProj]
  rfl

theorem weft_dim :
    z.weftRate s * (z.weft s).dim = (z.rad s).hl s ⊤ := by
  rw [← z.weaver_dim hs,CutMap.top]; rfl

theorem weaver_leak (U V : (z.X s).Sub) :
    z.weftRate s * (z.weaver s U).leak (z.weaver s V) =
      (z.rad s).hl s (U ⊔ V) - (z.rad s).hl s V := by
  rw [← z.weaver_dim hs,← z.weaver_dim hs,weaver_sup,← mul_sub]
  congr 1
  cash only [Sub.dim_inf_add_sup (z.weaver s U) (z.weaver s V)] unfold [Sub.leak]

/-- Two-sided Lipschitz for leakage. -/
theorem weaver_leak_bounds (U V : (z.X s).Sub) :
    z.G.res s.b⁻¹ * U.leak V ≤ z.weftRate s * (z.weaver s U).leak (z.weaver s V) ∧
    z.weftRate s * (z.weaver s U).leak (z.weaver s V) ≤ z.G.res s.a⁻¹ * U.leak V := by
  rw [z.weaver_leak hs,show U.leak V = (U ⊔ V).dim - V.dim by
    cash only [Sub.dim_inf_add_sup U V] unfold [Sub.leak]]
  exact ⟨(z.rad_sized hs).hl_slope_lower hs.inRange le_sup_right,
    (z.rad_sized hs).hl_slope_upper hs.inRange le_sup_right⟩

theorem weft_bounds :
    z.G.res s.b⁻¹ * (z.X s).dim ≤ z.weftRate s * (z.weft s).dim ∧
    z.weftRate s * (z.weft s).dim ≤ z.G.res s.a⁻¹ * (z.X s).dim := by
  simpa using z.weaver_leak_bounds hs ⊤ ⊥

end Station
end OAI.NumberTheory.RankCircuits.Square
