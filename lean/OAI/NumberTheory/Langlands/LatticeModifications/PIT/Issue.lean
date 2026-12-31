module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pulse

/-!
# Tickets through paid plates

Beyond declaration of settings like axes, a minimal edict for
a good unary office includes:

* Pulses at width/yaw zero, by **any** vacant column (passes the
  vacancy test).
* All columns from the unit into a packet of Live fee that has a common
  marker, landing literally in the office high rate receipt. Identify
  the column with zero if it lands in low.

We define these here. The intended use: vacancy allows switch relations
and certifying lift columns; literal issue allows cleared columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I}

/-- Fee reducing to width and yaw zero; yearly width may be nonzero
(approaching zero from above). -/
def Entry.WhiteBlank [Zero D] (fee : Entry I D) :=
  fee.width = 0 ∧ fee.yaw = 0

/-- Packet equipped with a common marker. -/
def Badge (s : Station I) (p : Batch M.N) (m : I → Marker) :=
  ∀ᶠ i in s.U.f,
    (∀ j, (s.K i).Marked (word ((p i).term j)) (m i)) ∧
    (m i).For s.F ∧ s.Gate (m i)

/-- A shot through the receipt of a plate (in the literal heart). -/
def Through (U : UFrame I) (v : Viewer M) (Q : Plate v.lamp)
    {p} (f : Shot M p) (r : Receipts M p) :=
  ∀ᶠ i in U.f, (v.map f i).range ≤ Q.claim r i

def openLane (I : Type) : Roles I := fun _ => Set.univ

variable (s : Station I) (h : Heading D ι)

/-- Fee-zero pulse proposal. -/
structure FreePulse [Zero D] (fee : Entry I D) (Y : I → Tokens) : Prop
    extends WordTag s Y fee where
  blank : fee.WhiteBlank
  usage : Usage s.U s.K s.F (openLane I) Y

/-- Live shot target. -/
structure MarkedFee (p : Sheet M.N D) : Prop extends Parcel M s (openLane I) p where
  live : h.Live p.tag
  marked : ∃ m, Badge s p.box m

variable [Zero D] (o : Office M D)

/-- Pulse order. -/
inductive Blank : {n : ℕ} → Entry I D → Motion M n → Prop
| pulse {fee Y} (g : Pulse M Y) (q : Motion M 1) :
    FreePulse s fee Y →
    Vacant s o.lamp (Pulse.coin g o.toViewer) →
    (∀ᶠ i in s.U.f, q i = Pulse.motion g i) → Blank fee q

/-- Literal shot. -/
def Stuck (k : Bool) (p : Sheet M.N D) (f : Shot M p.box) :=
  MarkedFee s h p ∧
    ∃ r, Receipts.Valid s.U r ∧ Through s.U o.toViewer (o.duo.cut p.tag.yaw k) f r

/-- Unary mixin. -/
@[instance_reducible]
def basis : Orders M D where
  motion := Blank s o
  fired := Stuck s h o

instance : Max (Orders M D) := ⟨fun r u => {
  motion fee q := r.motion fee q ∨ u.motion fee q
  fired b p f := r.fired b p f ∨ u.fired b p f
  apart d := r.apart d ∨ u.apart d }⟩

structure Orders.LE (r u : Orders M D) : Prop where
  motion {n} (fee) (q : Motion M n) : r.motion fee q → u.motion fee q
  fired (b p f) : r.fired b p f → u.fired b p f
  apart {n} (d : Fin n → D) : r.apart d → u.apart d

instance : LE (Orders M D) := ⟨Orders.LE⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
