module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray

/-!
# Unary PM output
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
open Tide

/-- Zig-zag of unary tapes through Swarms. -/
inductive Spools (s : Station I) (p : Lamps M) (x : Qty) (r : Region M) :
    Batch M.N → Batch M.N → Prop where
  | edge {X Y} (f : Tape M X Y) :
      Swarm s x X → Swarm s x Y → f.Neutral s p → Hardy s p f → f.Uses s.U r →
      Spools s p x r X Y
  | symm {X Y} : Spools s p x r X Y → Spools s p x r Y X
  | trans {X Y Z} : Spools s p x r X Y → Spools s p x r Y Z → Spools s p x r X Z

/-- Unary movement property at a nominal width. -/
def Spindle (s : Station I) (p : Lamps M) (x : Qty) : Prop :=
  ∀ {X X' u u' m m' c}, Swell M s x X u m c → Swell M s x X' u' m' c →
    ∀ {r}, BankZone s.U r → Spools s p x r X X'

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
