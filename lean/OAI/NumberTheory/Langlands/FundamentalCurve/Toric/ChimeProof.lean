module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.ChimePack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Normalize.BSPackProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.AdmitProof

/-!
# Chime collision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Optimization.Langlands

open ArithmeticIntersections Arith

theorem chimeCollision {R : Arith} [Coherent R] [NeutralTensor R]
    (pack : Thermal.Packing.{0}) : ChimeCollision R := by
  intro _ _ _ _ _ _ _ p x
  exact Chime.collision (admitEstimates p) (Normalize.packingOfThermal pack)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
