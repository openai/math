module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotor
public import OAI.NumberTheory.Langlands.ShapeBatch

/-!
# Binary dust: syntax

Papers 4/5, vacuum. This variant uses two multipliers for each grain,
and signed sections given by the (strict) kernel of one matrix. This
file sets up the matrix and signed multiplication syntax.

* `Problem`: a matrix of overlap equations
* `Mill`: ordinary book plus grain rotors
* `Mill.emit`: use one multiplier
* `Mill.problem`: dust equations
* `Weave`: signed sections sitting inside the column space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

/-- A system of overlaps. `V`: variable indices, `E`: equation indices.
Each equation compares two things, one for each bool. -/
structure Problem (N : Ac) (V E : Type) where
  X : V → N
  Y : E → N
  src : E → Bool → V
  leg : ∀ e k, Mor (X (src e k)) (Y e)

namespace Problem

variable {N : Ac} {V E : Type} (P : Problem N V E)

def Solves {Z : N} (x : ∀ i, Mor Z (P.X i)) : Prop :=
  ∀ e, x _ ≫ₐ P.leg e false = x _ ≫ₐ P.leg e true

def map {C : Ac} (F : AF N C) : Problem C V E where
  X v := F (P.X v)
  Y e := F (P.Y e)
  src := P.src
  leg e k := F.map (P.leg e k)

abbrev col [Finite V] := bipro P.X
abbrev row [Finite E] := bipro P.Y

variable [Finite V] [Finite E]

def d : Mor P.col P.row :=
  bipro.lift fun e => (bipro.proj _ _ ≫ₐ P.leg e false) -
    (bipro.proj _ _ ≫ₐ P.leg e true)

theorem d_proj (e) : P.d ≫ₐ bipro.proj P.Y e =
    (bipro.proj _ _ ≫ₐ P.leg e false) - (bipro.proj _ _ ≫ₐ P.leg e true) :=
  bipro.lift_proj ..

end Problem

variable {α : Type}

section

variable {G : Finset α}

/-- Binary assignments, represented as subsets. -/
abbrev Bits (G : Finset α) := ↥(G.powerset)

theorem Bits.sub (s : Bits G) : s.val ⊆ G := Finset.mem_powerset.mp s.prop

def Bits.top (G : Finset α) : Bits G :=
  ⟨G, Finset.mem_powerset.mpr Finset.Subset.rfl⟩

variable [DecidableEq α]

def Bits.res (s : Bits G) (H : Finset α) : Bits H :=
  ⟨s.val ∩ H, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

/-- Two assignments differing at `j`, ordered. -/
structure AreMates (j : α) (lo hi : Bits G) : Prop where
  notMem : j ∉ lo.val
  eq : insert j lo.val = hi.val

theorem AreMates.mem {j} {lo hi : Bits G} (h : AreMates j lo hi) : j ∈ G :=
  hi.sub (by rw [← h.eq]; exact Finset.mem_insert_self ..)

/-- An edge between mates (one dust equation). -/
structure Pair (G : Finset α) where
  j : α
  lo : Bits G
  hi : Bits G
  mates : AreMates j lo hi

def Pair.src (e : Pair G) : Bool → Bits G
  | false => e.lo
  | true => e.hi

instance : Finite (Pair G) := by
  let f (e : Pair G) : G × Bits G × Bits G := (⟨e.j, e.mates.mem⟩, e.lo, e.hi)
  refine Finite.of_injective f ?_
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
  cases h
  rfl

noncomputable instance : Fintype (Pair G) := Fintype.ofFinite _

end

/-- Signed page label: ordinary base word A, set G of grain IDs.
Grain IDs are themselves ordinary increments. -/
structure Cell (α : Type) where
  A : Finset α
  G : Finset (Finset α)

structure Cell.Fits (c : Cell α) (F : Finset α) : Prop where
  sub : c.A ⊆ F
  grains : c.G ⊆ F.powerset
  apart {j} : j ∈ c.G → Disjoint c.A j

structure Join [DecidableEq α] (c d e : Cell α) : Prop where
  base : CatWords c.A d.A e.A
  dust : CatWords c.G d.G e.G

/-- A book with grain rotors. -/
structure Mill (N : Ac.{0}) (α : Type) [Tensor N] where
  b : Book N α
  r : RotorSet fun j => bip (b.v j) (b.v j)

variable {N : Ac.{0}} [Tensor N]

namespace Mill

variable (m : Mill N α)

/-- Carrier. -/
abbrev car (H : Finset (Finset α)) := m.r.book.v H

/-- Ordinary term with carrier. -/
abbrev term (A : Finset α) (H : Finset (Finset α)) := m.b.v A ⊗ₒ m.car H

/-- Term multiplication. -/
def mul (c d e : Cell α) :
    Mor (m.term c.A c.G ⊗ₒ m.term d.A d.G) (m.term e.A e.G) :=
  (tInterchange ..).hom ≫ₐ m.b.mul c.A d.A e.A ⊗ₐ m.r.book.mul c.G d.G e.G

def proj (j : Finset α) : Bool → Mor (bip (m.b.v j) (m.b.v j)) (m.b.v j)
  | false => bip.fst
  | true => bip.snd

def turn (H : Finset (Finset α)) (j : Finset α) (k : Bool) :
    Mor (m.car H) (m.b.v j ⊗ₒ m.car H) :=
  m.r.turn H j ≫ₐ m.proj j k ▷ₐ _

/-- Apply one multiplier for a grain in H. -/
def emit (A B : Finset α) (H : Finset (Finset α)) (j : Finset α) (k : Bool) :
    Mor (m.term A H) (m.term B H) :=
  m.b.v A ◁ₐ m.turn H j k ≫ₐ (tAssoc ..).inv ≫ₐ m.b.mul A j B ▷ₐ _

variable [DecidableEq α]

structure Valid (F : Finset α) : Prop where
  book : m.b.Valid F
  rotor : m.r.Valid F.powerset

/-- Binary dust equations. Intended for H containing G. -/
def problem (A : Finset α) (H G : Finset (Finset α)) :
    Problem N (Bits G) (Pair G) where
  X _ := m.term A H
  Y e := m.term (A ∪ e.j) H
  src := Pair.src
  leg e := m.emit A _ H e.j

abbrev cell (c : Cell α) := m.problem c.A c.G c.G

end Mill

/-- Signed sections sitting inside the column space. -/
structure Weave (N : Ac.{0}) (α : Type) [Tensor N] [DecidableEq α] extends Mill N α where
  v : Cell α → N
  inc (c) : Mor (v c) (toMill.cell c).col
  retract (c) : Mor (toMill.cell c).col (v c)

namespace Weave

variable [DecidableEq α] (w : Weave N α)

/-- Cell coordinates. -/
def coord (c : Cell α) (s : Bits c.G) : Mor (w.v c) (w.term c.A c.G) :=
  w.inc c ≫ₐ bipro.proj _ s

/-- Multiplication on signed sections. -/
def mult (c d e : Cell α) : Mor (w.v c ⊗ₒ w.v d) (w.v e) :=
  bipro.lift (fun s : Bits e.G =>
    w.coord c (s.res _) ⊗ₐ w.coord d (s.res _) ≫ₐ w.toMill.mul c d e) ≫ₐ w.retract e

/-- Ordinary-to-signed. -/
def ordinary (A : Finset α) : Mor (w.b.v A) (w.v ⟨A,∅⟩) :=
  bipro.lift (fun _ => (tRUnit _).inv ≫ₐ w.b.v A ◁ₐ w.r.book.unit) ≫ₐ w.retract ⟨A,∅⟩

structure Cycles (F : Finset α) : Prop extends w.toMill.Valid F where
  split {c : Cell α} : c.Fits F → w.inc c ≫ₐ w.retract c = aid _
  complex {c : Cell α} : c.Fits F → w.inc c ≫ₐ (w.cell c).d = 0

/-- Every solution factors, even tensored with an arbitrary spectator. -/
structure Full (F : Finset α) : Prop extends w.Cycles F where
  factor {c : Cell α} : c.Fits F →
    ∀ {X Z} (f : Mor X ((w.cell c).col ⊗ₒ Z)),
      f ≫ₐ (w.cell c).d ▷ₐ Z = 0 →
      f ≫ₐ w.retract c ▷ₐ Z ≫ₐ w.inc c ▷ₐ Z = f

/-- For use even without fullness (e.g. specialization). -/
structure Valid (F : Finset α) : Prop extends w.Cycles F where
  plain {A} : A ⊆ F → w.retract ⟨A,∅⟩ ≫ₐ w.inc ⟨A,∅⟩ = aid _
  compat {c d e : Cell α} : Join c d e → e.Fits F →
    ∀ s, w.mult c d e ≫ₐ w.coord e s =
      w.coord c (s.res _) ⊗ₐ w.coord d (s.res _) ≫ₐ w.mul c d e

end Weave

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
