/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Radar
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Shine
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Hoist
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

/-- New hot operations. -/
abbrev stencil : Printing z.toSheets :=
  { z.printing with
    Y s p a := (z.hull s p a).obj
    ey := z.launch
    resY := z.clipHull
    radY := z.radar

    permit := z.permits
    fly := z.carry
    cost s p m := z.unit * z.wharf s p m

    Y₂ s p := (z.hull₂ s p).obj
    ey₂ := z.launch₂
    ver₂ := z.upright₂
    res₂ := z.clipHull₂
    tray := z.basket
    pour := z.drain

    Lens s t p := (z.glass s t p).obj
    lo := z.sightLo
    hi := z.sightHi
    focus := z.shrinkGlass
    beam := z.shine

    cut := z.snip
    arc := z.lunar

    legal_Y := by legal
    legal_ey := by legal
    legal_resY := by legal
    legal_radY := by legal
    legal_fly := by legal
    legal_cost := by legal
    legal_Y₂ := by legal
    legal_ey₂ := by legal
    legal_ver₂ := by legal
    legal_res₂ := by legal
    legal_tray := by legal
    legal_pour := by legal
    legal_Lens := by legal
    legal_lo := by legal
    legal_hi := by legal
    legal_focus := by legal
    legal_beam := by legal
    legal_cut := by legal
    legal_arc := by legal

  }

/-- Plates with these operations. -/
abbrev press := z.hoist z.stencil

lemma mild {x y : ℝˢ} (h : x ≤ₐ[z.sharp.v] y) : x ≤ₐ[z.G.v] y := z.sharp_eq ▸ h

lemma mildEq {x y : ℝˢ} (h : x =ₐ[z.sharp.v] y) : x =ₐ[z.G.v] y := z.sharp_eq ▸ h

variable {z} {s : Slot} {p : HPrime} {a b : Mode} {A : z.localMat p}

lemma flies_iff : z.press.Flies s p a b A ↔ z.Visa s a b A := z.permits_spec ..

end Boat
end OAI.NumberTheory.RankCircuits.Square
