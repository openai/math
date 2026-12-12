module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-!
# Geometric panels

This adapts the original geometric families proof.

Uses and adapts this project throughout; see previous GeometricFamilies modules.
-/

@[expose] public noncomputable section
open AlgebraicGeometry Matrix Module
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open MarkedSystems GeometricFamilies

variable {H : Hall} {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
    {X : Cell (SchFT H.A)} {i : ℤ}

namespace GeometricFamilies.Marking
variable (m : Marking H n X i)

structure DefinesRail (R : HodgeSystem p H n) : Prop extends DefinesArithmeticTransport m R.toArithmeticSystem where
  mhs (s : H.Mark) : FitsMHS _ (m.b s) (R.fiber s)

structure DefinesPeriodFrame (d : Basis n H.A (X.HN i)) (P : Panel p H n) : Prop
    extends DefinesRail m P.toHodgeSystem where
  period (s : H.Mark) : FitsPeriod _ (m.b s) d (P.P s)
end GeometricFamilies.Marking

/-- Geometric generators (before also including Tate generators).
Uses a single frame; one can take frames after restricting to smaller opens. -/
def MarkedSystems.Panel.Geo (P : Panel p H n) : Prop :=
  ∃ (C : Cell (SchFT H.A)) (j : ℤ) (m : Marking H n C j) (d : Basis n H.A (C.HN j)),
    Source C ∧ m.DefinesPeriodFrame d P

end OAI.NumberTheory.Transcendence.PeriodBounds
