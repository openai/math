module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Accord

/-!
# The orders of a unary paid tester

For a single lamp through a depth window: use

* the issuance basis at the duo's prices;
* movements licensed by a schedule of axis steps;
* selected pure scalar orders;
* relief squares, at pairs of fees with disjoint supports.

Keeping this little syntax explicit is useful also to clients needing
compatibility with a second tester. One needn't authorize every instruction
the office can approve.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Wall Supply

variable {I D : Type}

/-- The discretionary part. -/
structure Teller (M : Machine I) (D : Type) where
  schedule : Schedule M D
  emits : D → Sun M → Bool → Prop

namespace Teller

variable {R : Roster} {S : Wall.Shape R} {F : Face} {M : Machine I}

@[instance_reducible]
def apart (M : Machine I) (Q : Counter S F) : Orders M Q.Yaw where
  motion _ _ := False
  fired _ _ _ := False
  apart := Q.Squares Q.bill

section

variable (s : Station I) (Q : Counter S F) (o : Office M Q.Yaw) (t : Teller M Q.Yaw)

/-- Yaw orders. -/
@[instance_reducible]
def orders : Orders M Q.Yaw :=
  basis s Q.ledger.heading o ⊔ t.schedule.orders s ⊔ Sun.orders s.U t.emits ⊔ apart M Q

theorem apart_iff {n} (d : Fin n → Q.Yaw) :
    (t.orders s Q o).apart d ↔ Q.Squares Q.bill d := by
  change (((False ∨ False) ∨ False) ∨ Q.Squares Q.bill d) ↔ _
  simp

end

variable (w : Wharf M) (Q : Counter S w.st.F) (o : Office M Q.Yaw) (t : Teller M Q.Yaw)

/-- Tester at a wharf. -/
@[instance_reducible]
def edict : Edict M Q.Yaw Q.ι where
  toWharf := w
  head := Q.ledger.heading
  toOrders := t.orders w.st Q o

theorem motion_iff {n} (fee) (q : Motion M n) :
    (t.edict w Q o).motion fee q ↔
    Blank w.st o fee q ∨ (t.schedule.orders w.st).motion fee q ∨
    Sun.MotionOrder w.st.U t.emits fee q := by
  change (((_ ∨ _) ∨ _) ∨ False) ↔ _
  rw [or_false]
  exact or_assoc

theorem shot_iff (b p f) :
    (t.edict w Q o).fired b p f ↔
    Stuck w.st Q.ledger.heading o b p f ∨ Sun.ShotOrder t.emits b p f := by
  change (((_ ∨ False) ∨ _) ∨ False) ↔ _
  rw [or_false]
  exact or_congr ⟨fun h => h.resolve_right not_false, Or.inl⟩ Iff.rfl

end Teller

end OAI.NumberTheory.Langlands.LatticeModifications
