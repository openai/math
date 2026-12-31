module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EdgePay

/-!
# Continuing a plate through width fibers

`Gentle`: marked word tending to a white rational target,
but not necessarily eventually at or above it (nor at any fixed
smaller target on which the plate already squeezes).
Nonnegative actual width required, and role spare.

`Renewal`: a continuation agrees at strict tests and is respected
by inserting floated mints along all gentle tests. This is at
the *plate* level: thus cut values on plain words defined annually;
signed values via slips as usual.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable (s : Station I)

structure Gentle (y : Qty) (m : I → Marker) (A : I → Tokens) : Prop where
  white : s.F.White y
  current : ∀ᶠ i in s.U.f, s.F.supports (A i).width
  nonneg : ∀ᶠ i in s.U.f, 0 ≤ (A i).width
  tendsto : Tendsto (fun i => (A i).width) s.U.f (𝓝 y)
  allowed : Allowed s.U s.K s.F A
  spare : RoleSpare s.U A
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)

structure Tender (D : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F D
  spare : RoleSpare s.U D
  width : HasWidth s.U s.F D 0

abbrev EvenBle (p : Lamps M) (m : I → Marker) {X : ∀ i, (p i).C}
    (U V : ∀ i, Sb (X i)) :=
  Ble s p m U V ∧ Ble s p m V U

structure Renewal (y : Qty) (P Q : Plate p) : Prop where
  strict {m A} : Gentle s y m A → (∀ᶠ i in s.U.f, y ≤ (A i).width) →
    ∀ r t, Auth s A r → Auth s A t →
      EvenBle s p m (fun i => P.signed i (A i) (r i)) (fun i => Q.signed i (A i) (t i))
  pays {m A D} (g : Coins M D) :
    Gentle s y m A → Tender s D → Fits s A m D →
    (∀ᶠ i in s.U.f, Mint M i (D i) (g i)) →
    ∀ r t, Auth s A r → Auth s (fun i => A i ∪ D i) t →
      EvenBle s p m (fun i => (kick p (g i) (A i)).push (Q.signed i (A i) (r i)))
        (fun i => Q.signed i (A i ∪ D i) (t i))
  bump {m A D} (g : Coins M D) :
    Gentle s y m A → Tender s D → Fits s A m D →
    (∀ᶠ i in s.U.f, Mint M i (D i) (g i)) →
    OrdMark s y (fun i => A i ∪ D i) m →
      EvenBle s p m (fun i => (kick p (g i) (A i)).push (Q.cut i (A i)))
        (fun i => P.cut i (A i ∪ D i))

/-- Tiny positive tender dominating a prescribed tiny deficiency on the face. -/
structure Advance (A : I → Tokens) (d : I → Qty) (D : I → Tokens) : Prop
    extends Tender s D where
  steps : ∀ᶠ i in s.U.f, (D i).Plain ∧ (D i).Steps
  fresh : ∀ᶠ i in s.U.f, Disjoint (A i) (D i)
  before : ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens →
    (s.K i).Before (D i) m.word
  covers : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, max 0 (d i c) < (D i).width c

class LoanBank : Prop where
  renew {I : Type} {M : Machine I} {p : Lamps M} {s} {y} {P : Plate p} :
    Aboard s p → Squeeze s y y P P → ∃ Q, Renewal s y P Q
  advance {I : Type} {s : Station I} {A d} :
    s.Adjusted → RoleSpare s.U A → Tendsto d s.U.f (𝓝 0) → ∃ D, Advance s A d D

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
