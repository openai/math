module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Markers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-!
# Markers from the physical-rate-one Gaussian lift

Uses lift time one. The heat of the reading at distance one if target
alphabet nontrivial, using physical rate one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections EN Arith

/-- Thermal marker. -/
def markers {R : Arith} [HaveSys] [Coherent R] {N : Sky finiteKit R}
    (G : GLift N) : Markers R where
  bundle A := (G.row 1 A).bdl
  mark {_ E} r := G.flag 1 (readLine N.gen r (Real.sqrt (Real.log (Nat.card E)))⁻¹)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
