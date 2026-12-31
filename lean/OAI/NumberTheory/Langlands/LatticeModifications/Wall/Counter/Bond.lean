module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cure
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Shelter

/-!
# Tester covenant criterion (edict)

Requires basic algebras of the tester. Full criterion aimed at
issuing a valid paying till; handshake criterion when e.g.
comparing two such via a lesser tester.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open PIT Lab
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {I D : Type} {M : Machine I} [AddCommGroup D]
    (Q : Counter S σ) (e : Edict M D Q.ι) (b : Q.E →+ D)

def Radiant (d : Q.E) (kill : Bool) :=
  ∃ c : Sun M, e.guard.OK e.st.U c.shot ∧ c.Emits e.st.U e.toOrders (b d) kill

/-- Agreement of actions and undoing by scalars. -/
structure Bond : Prop where
  healthy : Q.Healthy
  basic : e.Basic
  accord : Q.Accord e.head b
  scalar (p : ℚ≥0) : 0 < p → Q.Radiant e b (p • Q.costs.scalar) false
  kill : ∃ k : ℕ, 0 < k ∧ Q.Radiant e b (k • Q.costs.scalar) true

structure FullBond : Prop extends Q.Bond e b where
  squares {n} (d : Fin n → D) : Q.Squares b d → e.apart d
  cure (d z) : Q.Protected (qr z) d → ∃ a : Crew M D, a.Sound e ∧ a.Cure e (b d) z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
