module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI.Verify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceContactClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.RakeAPI.RakeClosure

/-! Endpoint of the vertical peel construction. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections FundamentalCurve

theorem KilnAPI.proved : KilnAPI := by
  exact @KilnAPI.verify Arith.HaveTiltTrick.proved KernelAPI.proved ActiveTapeAPI.proved
    PenaltyAPI.proved DiagonalAPI.proved DeepDiagonalAPI.proved RakeAPI.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity
