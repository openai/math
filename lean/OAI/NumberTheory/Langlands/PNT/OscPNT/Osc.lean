module

public import OAI.NumberTheory.Langlands.PNT.PNTEuler

/-! Oscillatory prime theorem interface (uniformity in frequency). -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real

class OscPNT : Prop where
  law {F : Type} [Field F] [NumberField F] {D : EulerData F} {b : ℕ}
    (hD : Admissible D b) (hz : OnLine D) :
    ∃ C > 0, ∀ (t X : ℝ), 1 ≤ X →
      ‖(ideals F).theta
          (fun v => primeCoeff D v * Complex.exp (Complex.I * t * (ideals F).L v)) X -
        b * (Complex.exp ((1 + Complex.I * t) * log X) / (1 + Complex.I * t))‖ ≤
        C * (√X * (1 + log X)^2 * (1 + log (2 + |t|)))

end OAI.NumberTheory.Langlands.PNT
