module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Paid

/-! Which descendant systems are considered. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
    (W : WireClass B.R) (U : B.R.wires.Sub)

structure Carriage.Ready {T : Tower B} {W : WireClass B.R} {U : B.R.wires.Sub}
    (D : Carriage T W U) : Prop where
  fixed : T.D.fiber.fix D.H = U
  paid : Paid W U

def Rides (H : Subgroup T.K) : Prop :=
  ∃ D : Carriage T W U, D.H = H ∧ D.Ready

/-- Restricted neutral system sufficiency condition, as in StructureAPI. -/
def Boards {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (m : PrimeMotion B.P G) : Prop :=
  ∃ (t : Tape B.P (1/50)) (l : t.Label G), t.Full ∧ l.Phase m ∧ W.HasTape t

structure HasRoutes {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (m : PrimeMotion B.P G) (c : T.K →ₜ* G) : Prop where
  boards : Boards WireClass.all m
  lie {W : WireClass B.R} : Boards W m → Rides T W m.D.sub c.toMonoidHom.ker
  fixed [Finite G] {W : WireClass B.R} : Boards W m → ∀ J : Subgroup G,
    Rides T W (fixedSystem m J) (J.comap c)

end OAI.NumberTheory.Langlands.FundamentalCurve
