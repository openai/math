module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-!
# Lamp operation conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

/-- Scalars on an additive category. -/
abbrev Scalar (C : Ac.{0}) := AT (AF.id C) (AF.id C)

namespace Lamp
variable {B : Bench} (p : Lamp B)

/-- Default cost setting seen by passive actors: short cost over unit cost. -/
def cost : Cost B.N where
  rank := B.rank
  cost f := p.short (B.F.map f) / p.unit

/-- Scalar compatibility with the action on evaluated wires. -/
def Compatible (a : Scalar p.C) : Prop :=
  ∀ X E : B.N, a.app (p.eval (X ⊗ₒ E)) =
    p.eye.active.wr (a.app (p.eval X)) E

/-- Good lamps. -/
structure Good : Prop where
  rich : p.eye.Rich
  unit_pos : 0 < p.unit
  wr : p.Compatible p.τ
  flat : ∃ a : Scalar p.C, ∀ X, (a.app (p.eval X)).ker = p.deep (p.eval X)

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
