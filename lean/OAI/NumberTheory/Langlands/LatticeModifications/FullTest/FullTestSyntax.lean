module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test

/-!
# Broad packets and full tester recipe
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} {M : Machine I}

/-- Year fields are *bounds*, not necessarily the widths. -/
structure Wide {N : I → Ac.{0}} (s : Station I) (p : Sheet N Idle) : Prop where
  approaches : Approaches s.U s.F p.tag.year p.tag.width
  allowed : Allowed s.U s.K s.F p.box.use
  term : ∀ᶠ i in s.U.f, ∀ j,
    let x := (p.box i).term j
    deg (word x) = x.g ∧ p.tag.width ≤ (word x).width ∧ (word x).width ≤ p.tag.year i

structure Broad (M : Machine I) (s : Station I) (r : Roles I) (p : Sheet M.N Idle) : Prop
    extends Wide s p where
  usage : Usage s.U s.K s.F r p.box.use
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M p.box i ≤ c

structure Stock (M : Machine I) where
  w : Wharf M
  v : Viewer M
  /-- Optional further schedule policy on the whole token inventory of a packet. -/
  policy : (I → Tokens) → Prop := fun _ => True

namespace Stock
variable (S : Stock M)

abbrev s := S.w.st
abbrev U := S.s.U
abbrev F := S.s.F
abbrev E := bare S.w S.v

structure OK (p : Sheet M.N Idle) : Prop extends Broad M S.s S.w.roles p where
  policy : S.policy p.box.use

/-- Strict viewer zero. -/
def Null {p q} (f : MX M p q) :=
  ∀ᶠ i in S.U.f, ∀ j k l, (S.v.lamp i).eye.map ((f.val i j).at k l).arr = 0

variable {n : ℕ}

/-- Convoys may use gains of different year-width per term,
but for each row selection we require a genuine E-motion with
the given width label. Compare E's Candidate. -/
structure Cast (c : Convoy M Idle n) : Prop where
  motion (m) : c.Selects S.U m →
    ∃ y, S.E.motion {c.fee with year := y} m
  sound : ∀ᶠ i in S.U.f, ∀ k, (c.hop i k).Sound

/-- Disjoint ordinary Koszul string, at a positive-direction gain,
  common across the packet. Auxiliary tensor chips rank-one;
  each chip fires in at most one direction (`Pressed`). -/
def Cord (q : Motion M n) (g : Entry I Idle) : Prop :=
  0 < n ∧ g.width ≠ 0 ∧ g.year = (fun _ => g.width) ∧
  ∃ Y, Radii S.s q g Y ∧
    ∃ f : ∀ j, StepOp (Y j) (ped q),
      Executes S.s q S.v (fun j => .ofStep (f j)) ∧
      ∀ᶠ i in S.U.f, ∃ k, Pressed
        (fun _ A v => A.Plain ∧ (M.bench i).rank v.carrier = 1)
        k (Forge.mixer f i)

/-- Either a vacuum convoy (one differential with gain of limiting width zero)
or a common ordinary Koszul string on the whole packet. -/
def Prescribed (c : Convoy M Idle n) : Prop :=
  (n = 1 ∧ c.fee.width = 0) ∨
    ∃ q, S.Cord q c.fee ∧ c.hop = (fun i _ => q i)

@[implicit_reducible]
def book : Program M S.U Idle S.F where
  ok := S.OK
  inv b p q f := p.tag.width ≤ q.tag.width ∧
    f.Uses S.U S.w.region ∧ (b = true → S.Null f)
  cube {n} X :=
    (n = 0 ∧ rank M S.U (X.obj ⊥).box = 0) ∨
    ∃ c, S.Cast c ∧ S.Prescribed c ∧ X = c.board
  lab := S.E.program.lab
  cone := S.E.program.cone

abbrev Packet := S.book.Packet
abbrev test := S.book.test

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
