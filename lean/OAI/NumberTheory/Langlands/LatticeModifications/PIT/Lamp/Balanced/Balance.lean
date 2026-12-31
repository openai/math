module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Normalized bare lamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace PIT.Lamp

open scoped Ac

/-- Requirements at a bare year. -/
structure Balanced {B : Bench} (p : Lamp B) : Prop extends p.Full where
  dark (X) : p.τ.app X = 0
  scale : p.eye.scale = 1
  factor : p.factor = 1
  unit : p.unit = 1

end PIT.Lamp

end OAI.NumberTheory.Langlands.LatticeModifications
