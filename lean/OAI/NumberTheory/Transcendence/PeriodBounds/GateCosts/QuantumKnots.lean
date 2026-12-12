module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumWire

/-!
# Quantum knot syntax
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation

variable {X A : Type} (Q : Type) [AddCommGroup A]

/-- PhaseTest offset. Maps from shifted coordinates to bare coordinates. -/
def offset (s : X → A) : Equiv.Perm (X × A × Q) where
  toFun v := (v.1, v.2.1 - s v.1, v.2.2)
  invFun v := (v.1, v.2.1 + s v.1, v.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Quantum knot with auxiliary wire Q, middle coordinate is `a+s(x)`. -/
def loopKnot [OperatorBounds] [Stabilize.{1,1}] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ) (Q : Type)
    [Finite X] [Nonempty X] [Finite A] [Finite Q] [Nonempty Q]
    (D : ℝ) (s : X → A) : Dome F.C F.Bin (F.page n (X × A × Q)) :=
  run (F.mapG n (offset Q s)) (reader F n X (A × Q) (-D) 0 1)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
