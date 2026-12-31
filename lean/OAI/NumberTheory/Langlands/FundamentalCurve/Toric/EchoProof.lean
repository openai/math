module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Echo
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.EchoPack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ChimeProof

/-!
# Echo closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Optimization.Langlands

open ArithmeticIntersections Arith

theorem echo {R : Arith} [Coherent R] [NeutralTensor R] [Excess R]
    (pack : Thermal.Packing.{0}) : Echo R := by
  exact echo_of_collision (chimeCollision pack)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
