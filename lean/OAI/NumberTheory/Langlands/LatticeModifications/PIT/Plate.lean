module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
public import OAI.NumberTheory.Langlands.CubeGap

/-!
# Plates (operational representatives)

Lattice/state at an ordinary word, given as an actual subobject in a lamp.
Only tested asymptotically, after dividing costs by the unit of a leading marker.

Definitions also for passive increments: carried operations adjoining a bundle
of tokens. Cost tests of inclusions involving an increment acting on a mark.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

abbrev Qty := Col → ℚ

variable {I : Type}

/-- Nominal width x, same face, with possible fixed padding.
Equivalent to `Approaches` when padding is zero. -/
structure Near (s : Station I) (y : I → Qty) (x : Qty) : Prop where
  supports : s.F.supports x
  current : ∀ᶠ i in s.U.f, s.F.supports (y i)
  le : ∀ᶠ i in s.U.f, x ≤ y i
  upper : ∀ c ε, 0 < ε → ∀ᶠ i in s.U.f, y i c ≤ x c + s.pad + ε

/-- Test input: words of an ordinary positive width, with leading marker m. -/
structure Mark (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop where
  white : s.F.White x
  width : Near s (fun i => (A i).width) x
  allowed : Allowed s.U s.K s.F A
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  trim : s.trim A

/-- Plain Mark. -/
structure OrdMark (s : Station I) (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop
    extends Mark s x A m where
  plain : ∀ᶠ i in s.U.f, (A i).Plain

/-- Tokens placeable at input. -/
structure Fits (s : Station I) (A : I → Tokens) (m : I → Marker) (Y : I → Tokens) : Prop where
  disj : ∀ᶠ i in s.U.f, Disjoint (A i) (Y i)
  before : ∀ᶠ i in s.U.f, (s.K i).Before (Y i) (m i).word

/-- Chunk of fixed width (steps by default). -/
structure Steps (s : Station I) (x : Qty) (Y : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F Y
  terms : ∀ᶠ i in s.U.f, (Y i).Plain ∧ s.starts i (Y i)
  trim : s.trim Y
  width : ∀ᶠ i in s.U.f, (Y i).width = x

def Station.unit (s : Station I) (m : I → Marker) (i : I) : ℝ :=
  (s.s i).unit (m i)

variable (M : Machine I)

@[instance_reducible]
def Machine.book (i) := (M.R i).book

abbrev Machine.V (i) (A) := (M.book i).v A

abbrev Lamps := ∀ i, Lamp (M.bench i)

/-- Family of batteries. -/
abbrev Battery := ∀ i, M.N i

def RankOne (U : UFrame I) (E : Battery M) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).rank (E i) = 1

variable {M}

/-- Per-word plate. -/
def Plate (p : Lamps M) : Type :=
  ∀ i A, (p i).Cut (M.V i A)

variable {p : Lamps M}

abbrev Plate.cut (P : Plate p) (i) (A) : (p i).Cut (M.V i A) :=
  P i A

def Plate.wr (P : Plate p) (i) (A) (E : M.N i) :=
  (p i).wr (P.cut i A) E

instance : Top (Plate p) := ⟨fun _ _ => ⊤⟩
instance : Bot (Plate p) := ⟨fun _ _ => ⊥⟩
instance : Max (Plate p) := ⟨fun P Q i A => P.cut i A ⊔ Q.cut i A⟩
instance : Min (Plate p) := ⟨fun P Q i A => P.cut i A ⊓ Q.cut i A⟩

/-- Carried increment. -/
def StepOp (Y : I → Tokens) (E : Battery M) : Type :=
  ∀ i, Mor (E i) (M.V i (Y i) ⊗ₒ E i)

namespace StepOp

variable {Y : I → Tokens} {E : Battery M} (f : StepOp Y E)

abbrev val (i) : Mor (E i) (M.V i (Y i) ⊗ₒ E i) := f i

def act (i) (A B) : Mor (M.V i A ⊗ₒ E i) (M.V i B ⊗ₒ E i) :=
  Insert.one ((M.book i).mul A (Y i) B) (f.val i)

def spin (p : Lamps M) (i) (A B) :
    Mor ((p i).eval (M.V i A ⊗ₒ E i)) ((p i).eval (M.V i B ⊗ₒ E i)) :=
  (p i).eval.map (f.act i A B)

def push (P : Plate p) (i) (A B) :=
  (f.spin p i A B).push (P.wr i A (E i))

def pull (Q : Plate p) (i) (A B) :=
  (f.spin p i A B).pull (Q.wr i B (E i))

end StepOp

variable (s : Station I)

/-- Negligible in marker units. -/
def Small (p : Lamps M) (m : I → Marker) (X : ∀ i, (p i).C) : Prop :=
  Tendsto (fun i => (p i).ν (X i) / s.unit m i) s.U.f (𝓝 0)

/-- Inclusion in the limit. -/
def Ble (p : Lamps M) (m : I → Marker) {X : ∀ i, (p i).C}
    (P Q : ∀ i, Sb (X i)) : Prop :=
  Small s p m (fun i => (P i).defect (Q i))

/-- Plate inclusion on plain marks. -/
def OrdLE (x : Qty) (P Q : Plate p) : Prop :=
  ∀ A m, OrdMark s x A m →
    Ble s p m (fun i => P.cut i (A i)) (fun i => Q.cut i (A i))

/-- Operation respects pair of plates in the limit. -/
def OrdPay (x : Qty) (P Q : Plate p) {Y} {E : Battery M} (f : StepOp Y E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m Y →
    Ble s p m
      (fun i => f.push P i (A i) (A i ∪ Y i))
      (fun i => Q.wr i (A i ∪ Y i) (E i))

/-- Operation detects plate membership in the limit. -/
def OrdPull (x : Qty) (P Q : Plate p) {Y} {E : Battery M} (f : StepOp Y E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m Y →
    Ble s p m
      (fun i => f.pull Q i (A i) (A i ∪ Y i))
      (fun i => P.wr i (A i) (E i))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
