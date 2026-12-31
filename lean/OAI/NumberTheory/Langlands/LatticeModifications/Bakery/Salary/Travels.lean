module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary

/-!
# Tuition on a unary salary

A tuple paid at a live fee simultaneously carries cubic and relief
tests. For relief we use it at interior-positive fees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

open Wall

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
    {s : Station I} {v : Viewer M} {Q : Counter S s.F}

namespace Salary

variable (a : Salary s v Q)

/-- One button paid for at this fee. -/
def Pays {Y} (x : Button M Y) (w : Qty) (b : Q.Yaw) :=
  a.q.Voucher x a.orchard.native 0 (a.q.ink w) (a.fee b)

/-- One tuple paid for at this fee. -/
structure Tuition {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) (w : Qty) (b : Q.Yaw) : Prop where
  ample : a.orchard.dim < n
  live : Q.ledger.live w b
  play : ∃ x : ∀ j, Button M (Y j), Plays s f x ∧ ∀ j, a.Pays (x j) w b

end Salary

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
