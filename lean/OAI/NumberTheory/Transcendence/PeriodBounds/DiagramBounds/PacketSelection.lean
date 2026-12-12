module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.LocalPrices

/-! Thermal choices on an enlarged number field, and picks in each packet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison NumberField

variable {I : Type}

structure PacketField (L : Leaf I) where
  K : IntermediateField ℚ ℂ
  le : L.D ≤ K
  [nf : NumberField K]
  [ti : IsTotallyComplex K]
  ii : Complex.I ∈ K
  sqrt : (↑(Real.sqrt 2) : ℂ) ∈ K

attribute [instance] PacketField.nf PacketField.ti

variable {L : Leaf I} {i : I}

theorem PacketField.le_qbar (d : PacketField L) : d.K ≤ qbar :=
  le_algebraicClosure ℚ ℂ d.K

def PacketField.φ (d : PacketField L) : d.K →+* qbar :=
  (IntermediateField.inclusion d.le_qbar).toRingHom

def PacketField.packet (d : PacketField L) (i : I) : Set (d.K →+* ℂ) :=
  {σ | σ.comp (IntermediateField.inclusion d.le).toRingHom ∈ L.P i}

def PacketField.sel (d : PacketField L) (p : Pick L i) : d.K →+* ℂ :=
  p.σ.comp d.φ

theorem PacketField.mem (d : PacketField L) (p : Pick L i) : d.sel p ∈ d.packet i := p.has

structure PacketChoices (L : Leaf I) (U : Ultrafilter ℕ) where
  d : PacketField L
  prices : ExactCosts.Prices d.K
  book : PriceSelection.Book prices U
  pick (i : I) : Pick L i

variable {U : Ultrafilter ℕ}
abbrev PacketChoices.σ (c : PacketChoices L U) (i : I) := c.d.sel (c.pick i)
abbrev PacketChoices.fuel (c : PacketChoices L U) {k} (w : PriceSelection.Wick k U) (i : I) :=
  c.book.fuel w (c.σ i)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
