module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Marking
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Sync

/-!
# Travelling between cash registers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
open Filter PIT Supply Teller Pillar Bakery Wall
open scoped Ac

variable {I : Type} {M : Machine I}

/-- The ordinary plate tests grew, but clocks on old tests did not speed up unboundedly. -/
def UnitBound (s t : Station I) : Prop :=
  ∀ x A m, OrdMark s x A m →
    OrdMark t x A m ∧ ∃ C : ℝ, ∀ᶠ i in s.U.f, t.unit m i ≤ C * s.unit m i

structure Revisit (s t : Station I) (R : M.Revision) : Prop where
  season : t.U = s.U
  agrees : ∀ᶠ i in s.U.f, ∀ A ⊆ (s.K i).tokens, (M.revise R).V i A = M.V i A
  marks : UnitBound s t

namespace Till

variable {s t : Station I} {R : M.Revision} {v : Viewer M} {h : Holders v.lamp}
  {X Y : Roster} {S : Wall.Shape X} {T : Wall.Shape Y}
  {P : Counter S s.F} {Q : Counter T t.F}

structure Retails (a : Till s v h P) (b : Till t (v.revise R) h Q)
    (x : Qty) (c : P.Yaw) (d : Q.Yaw) : Prop where
  left : P.ledger.live x c
  right : Q.ledger.live x d
  high (r : ℚ) : 0 < r →
    b.era.Follows (a.era.marking (a.fee (r • c))) (b.fee (r • d))
  low : b.era.Follows (a.era.marking (addC (a.fee c) a.era.W))
    (addC (b.fee d) b.era.W)

end Till

class LinkKit : Prop extends TillKit where
  sync {I : Type} {M : Machine I} {s t : Station I}
    {R : M.Revision} {v : Viewer M} {h : Holders v.lamp}
    {X Y : Roster} {S : Wall.Shape X} {T : Wall.Shape Y}
    {P : Counter S s.F} {Q : Counter T t.F}
    {a : Till s v h P} {b : Till t (v.revise R) h Q} {x c d} :
    a.Opened → b.Opened → Revisit s t R → a.Retails (R := R) b x c d →
    a.deposit.Sync (R := R) b.deposit x c d

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
