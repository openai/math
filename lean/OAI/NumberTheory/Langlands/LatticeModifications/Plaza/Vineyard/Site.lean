module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune

/-!
# The geometry for a stationary exchange

The two slots have a common quake shape and a common parameter `j = 1`.
We keep the geometric data separate from the rest of the appointment, so
we can also start with geometry and ask for an appointment.

Used toward §101: comparing the pairing of the two charges to an integral.
This file only defines notation; `Vineyard.Fair` will be the corresponding
*criterion* elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open Supply Moray ArithmeticShtukas

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  {q : Nat.Primes} {l : S.Scope q}

/-- The geometry and some preparation data. -/
structure Vineyard (g : Rise l Unit) where
  t : Terrain l (fun _ => g.y ())
  θ : Choreo.Tune l (g.y ())
  K : Set S.clock.Color
  salon : Salon g
  a : ℚ

namespace Vineyard

variable {g : Rise l Unit} (v : Vineyard g)

/-- Use `high` (not `strait`). -/
abbrev σ := v.θ.high 1

/-- Y-face (left). -/
abbrev G := v.θ.pair.fx

/-- X-face (right). -/
abbrev F := v.θ.pair.fy

/-- Middle index (clock dimension is twice this). -/
abbrev m := v.salon.flare.m

end Vineyard
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
