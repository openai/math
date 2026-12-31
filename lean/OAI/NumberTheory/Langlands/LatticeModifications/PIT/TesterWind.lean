module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power

/-!
# Lamp wind

For evaluation a full lamp includes the action power on its whole
heart; also generators. Use `Aboard` as the strengthened foundation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {M : Machine I} {B : Bench}

open scoped Ac

/-- Full lamp; power and generating property. -/
structure Lamp.Full (p : Lamp B) : Prop extends Furnished p where
  runs : Nonempty p.eye.Power
  roof (X : p.C) : ∃ (Y : B.N) (f : Mor (p.eval Y) X), f.Epic

/-- Assumptions on a family supplying the engine. -/
structure Aboard (s : Station I) (p : Lamps M) : Prop extends Foundation s p where
  full : ∀ i, (p i).Full

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
