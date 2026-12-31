module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue

/-!
# Through ticket

Contexts stamped with a normal stamp. In front of the stamp can be any
parcel; then the context can run on any fresh request fitting before
the stamp. The final stamp is convenient for universal tests.

A passage predicate says which matrices are cleared to go to a reader on
live marked packets, and which are to read zero. It can characterize
more matrices than simply tester traffic (e.g., lifting the reader to
seeds).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} (s : Station I)

structure Marked (m : I → Marker) (p : Sheet M.N D) : Prop extends Clear s p where
  regular : s.Open p.box.use
  badge : Badge s p.box m
  mass : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i * s.unit m i ≤ c

def Lit (h : Heading D ι) (p : Sheet M.N D) :=
  (∃ m, Marked s m p) ∧ h.Live p.tag

abbrev FreeParcel (p : Sheet M.N D) := PIT.Parcel M s (openLane I) p

structure Context (M : Machine I) (D : Type) where
  stamp : Stamp M
  pre : Sheet M.N D

def Context.Use (x : Context M D) (A : I → Tokens) :=
  (∀ᶠ i in s.U.f, Disjoint (x.pre.box.use i) (A i)) ∧ s.Before A x.stamp.text

structure Context.OK (x : Context M D) : Prop where
  stamp : x.stamp.Normal s
  parcel : FreeParcel s x.pre
  before : s.Before x.pre.box.use x.stamp.text

@[instance_reducible]
def Context.sheet [AddCommGroup D] (x : Context M D) : Sheet M.N D :=
  x.stamp.sheet D * x.pre

/-- The reading domain arrows on lit sheets. -/
structure Passage (M : Machine I) (D : Type) where
  pass (k : Bool) (p q : Sheet M.N D) : MX M p.box q.box → Prop

namespace Passage
variable {s} (a : Passage M D) (r : Reader M D)

/-- Lawful action (can include extra unlit requests in pass, but
no practical need). -/
structure Reads (s : Station I) (h : Heading D ι) : Prop where
  zero (p q) : Lit s h p → Lit s h q →
    a.pass false p q 0 ∧ r.map p q 0 = 0
  id (p) : Lit s h p →
    a.pass false p p (MX.id _ _) ∧ r.map p p (MX.id _ _) = aid _
  add {p q f g} : Lit s h p → Lit s h q →
    a.pass false p q f → a.pass false p q g →
    a.pass false p q (f+g) ∧ r.map p q (f+g) = r.map p q f + r.map p q g
  seq {p q u f g} : Lit s h p → Lit s h q → Lit s h u →
    a.pass false p q f → a.pass false q u g →
    a.pass false p u (f.seq g) ∧ r.map p u (f.seq g) = r.map p q f ≫ₐ r.map q u g
  kill {p q f} : Lit s h p → Lit s h q →
    a.pass true p q f → a.pass false p q f ∧ r.map p q f = 0
  same {p q f g} : Lit s h p → Lit s h q → a.pass false p q f → f.Same s.U g →
    a.pass false p q g ∧ r.map p q f = r.map p q g

variable [AddCommGroup D]

/-- Passage for all edict traffic in contexts; also all
matrices at nondecreasing width and relaxing yaw (if allowed
by guard). -/
structure Admits (e : Edict M D ι) : Prop where
  growth (p q f) : Lit e.st e.head p → Lit e.st e.head q →
    (∀ᶠ i in e.st.U.f, p.tag.year i ≤ q.tag.year i) → e.head.relax p.tag.yaw q.tag.yaw →
    e.guard.OK e.st.U f → a.pass false p q f
  go (x : Context M D) {k p q f} :
    x.OK e.st → x.Use e.st p.box.use → x.Use e.st q.box.use →
    e.loom.OK p → e.loom.OK q →
    e.head.Live (x.sheet * p).tag → e.head.Live (x.sheet * q).tag →
    e.program.Go k p q f →
      a.pass k (x.sheet*p) (x.sheet*q) (f.wl x.sheet.box)

end Passage

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
