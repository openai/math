module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry

/-! Slot qualification for the center trace formula. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray Supply ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

/-- A viable appointment with unary palette and adequate probes in the chamber. -/
structure SlotReady (P : Pulp W) (g : Rise P.l Unit) (G : Face)
    (j : ℕ) (K : Set S.clock.Color) : Prop where
  viable : P.Viable
  sub : G ⊆ P.face
  ordinary : g.Ordinary
  cove : Cove g K P.t G j
  basis : ∃ B, ∀ p, ∃ x, S.clock.span (S.clock.bleed (P.t.sched.paint G x)) = Pi.single p 1 ∧
    ∀ a, |x a| ≤ B

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

