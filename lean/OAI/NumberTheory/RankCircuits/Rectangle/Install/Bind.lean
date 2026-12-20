/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Flight
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Masks
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Polish
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Trays
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Regatta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

theorem fitted : Pages z.press where
  toSectionPage := z.hoist_sections _
  toColdPage := z.hoist_cold _
  toFlightPage := z.flights
  toHotPage := z.heat
  toTrayPage := z.trays
  toEdgePage := z.edges
  toMaskPage := z.masks
  toDigitPage := z.digits
  toLensPage := z.lenses

end Boat

theorem regatta [PrismAPI] : Regatta := by
  intro z fair
  exact ⟨z.stencil,z.fitted,z.gauges,z.air,z.wind⟩

end OAI.NumberTheory.RankCircuits.Square
