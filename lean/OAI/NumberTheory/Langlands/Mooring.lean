module

public import OAI.NumberTheory.Langlands.Mark.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires
public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.Groupoid

/-!
# Marker wires

In constructing P9 packets each marker wire holds precisely a register
for its alphabet. A `Mooring` records these identifications.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.Regs

variable {Γ : SG} {R : Arith} (r : Regs Γ R)

def bundle (A : Γ) : R.Bundle := (r.row A).bdl

theorem rank_bundle (A : Γ) : (r.bundle A).rank = 1 := r.dim A

theorem neutral_bundle (A : Γ) : (r.bundle A).Neutral := r.neutral A

end ArithmeticIntersections.Regs

open ArithmeticIntersections Packet

namespace Mark

/-- Alphabet of a wire as a finite label. -/
abbrev lab (t : Tag) : Lab finiteKit := Lab.ofFinite (Alpha t)

end Mark

namespace BlochKato

/-- In a bank prepared as raw materials for a mega-bundle,
presence of marker registers on the designated tags. -/
structure Mooring {R : Arith} (r : Regs finiteKit.groupoid R) (B : Wires R) where
  iso (t : Tag) (ht : Mark.IsMarker t) :
    IsoA (r.bundle (Mark.lab t)).inB (B.bundle t).inB

end BlochKato

end OAI.NumberTheory.Langlands
