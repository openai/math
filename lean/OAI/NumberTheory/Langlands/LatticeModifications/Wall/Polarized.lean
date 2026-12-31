module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Projectivity condition on stages

We ask for an equivariant polarization. On models it should be vertical.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

structure Special.Polarized (Y : Special O) : Prop extends Y.Valid where
  ample : ∃ L : ELine Y.gd, RelAmple Y.map L.val

structure Model.Polarized (M : Model O T) : Prop extends M.Valid where
  ample : ∃ L : VLine M.param, RelAmple M.map L.line.val

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
