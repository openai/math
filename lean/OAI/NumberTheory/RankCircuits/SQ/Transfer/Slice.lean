/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Floor
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Kettle
public import OAI.NumberTheory.RankCircuits.Lens.CellCriterion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs

theorem dim_W (U : (z.X s).Sub) : k.W.Mod U.dim := by xtrop only [hs.mod_dim U]

theorem warm_W : s.Warm k.W z.G := by xtrop

variable {x : ℝˢ} (hx : k.f.Mod x) {U} (u : k.W.Mod ((bronze k s x).d U))
include hx u

/-- The cheaper horizontal bound on a projected cut. Rebate
is negligible compared to the footprint scale. -/
theorem kettle_floor {a b} (c : s.Cell a b) :
    (z.rad s).hl' s (((z.rad s).slice a b).image U) ≤ₐ[k.W.v]
      kettle k s U a b := by
  obtain ⟨afford,loss⟩ := hs.slice_release hx u a b
  xrtrop only [loss, hs.floor hx afford, hs.drip_slice c.2.1 x U, hs.wet_edge a,
    hs.wet_edge b, kettle_drip k s U a b]

theorem kettle_lower {a b} (c : s.Cell a b) :
    (z.rad s).hl s (((z.rad s).slice a b).image U) ≤ₐ[k.W.v]
      kettle k s U a b := by
  refine hs.on.cell_lower hs.warm_W (hs.dim_W U) (kettle_super k s U k.W) ?_ (by legal) c
  intro a b d
  have l := hs.on.hl_slice_at hs.warm_W d (Hom.image_le_range _ U) (hs.dim_W _)
  xtrop -triggers only [l, hs.kettle_floor hx u d]

/-- Full horizontal dominance on every affordable raw cut. -/
theorem read_lower :
    (z.rad s).hl s U ≤ₐ[k.W.v] (k.read s U).dim.val / k.len := by
  have l := hs.kettle_lower hx u s.full
  rw [hs.on.slice_image_all] at l
  xtrop only [l,kettle_full k s U]

/-- If the total physical reading fits inside horizontal length,
radial splitting follows along with local saturation of the bound. -/
theorem saturated (e : (k.read s U).dim.val / k.len ≤ₐ[k.f.v] (z.rad s).hl s U) :
    (z.rad s).Split k.f U ∧
    ∀ {a b}, s.Cell a b → (z.rad s).hl s (((z.rad s).slice a b).image U) =ₐ[k.f.v] kettle k s U a b := by
  have low {a b} (c : s.Cell a b) :
      (z.rad s).hl s (((z.rad s).slice a b).image U) ≤ₐ[k.f.v] kettle k s U a b := by
    xtrop only [hs.kettle_lower hx u c]
  have high : kettle k s U s.a s.b ≤ₐ[k.f.v] (z.rad s).hl s U := by
    xtrop only [kettle_full k s U,e]
  exact ⟨hs.on.cell_split (by xtrop only [hs]) (kettle_super k s U k.f) low high,
    hs.on.cell_eq (kettle_super k s U k.f) low high⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
