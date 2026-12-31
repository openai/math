module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Swap
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-!
# Customer switches from the PIT engine

API to the Wheel wind adapter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open PIT Supply

/-- Customer switching theorem. -/
class SwapKit : Prop where
  swap {I : Type} {M : Machine I} {L : Lamps M} {r : Station I} [Serre.Available.{0}] :
    Aboard r L → r.trim = RoleSpare r.U → (∃ m, Pinned r m) → Swap r L

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
