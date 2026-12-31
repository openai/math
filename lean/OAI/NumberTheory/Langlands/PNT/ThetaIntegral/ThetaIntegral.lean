module

public import OAI.NumberTheory.Langlands.PNT.Primes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integrated rational theta bound under RH. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real

class ThetaIntegral : Prop where
  bound : ∃ C > 0, ∀ T : ℝ, 0 ≤ T →
    |(∫ t in (0 : ℝ)..T, primes.theta (fun _ => (1 : ℝ)) (exp t)) - exp T| ≤ C * exp (T/2)

end OAI.NumberTheory.Langlands.PNT
