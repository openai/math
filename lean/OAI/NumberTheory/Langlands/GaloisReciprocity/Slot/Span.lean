module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.System
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Inside

/-!
# Asymptotic evidence for slot fusion

Pairwise slot arrows and product inequalities based on strict containment. These result
from passing wiring through an ultralimit. Conversely, in the presence of such evidence
and an interleaving identity, slot fusion follows, by constructing same-frame isomorphisms.
There is no need for a moving-frame continuity principle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

/-- The overlap inequality in (complementary) form convenient for reversal.
`joint` and `right` are nominal fractions *on complements*. `x` is the actual
union rank, `y` actual right rank. Total rank `t`. -/
def Balance (joint right t x y : ℝ) : Prop :=
  t - x - joint * t ∈ Set.Icc 0 (t - y - right * t)

variable {R : Arith} {P : PrimePlaces R} {t : Terrain} {L : ℝ}

/-- Strictly-contained-frame arrow system for a pair of tapes. -/
abbrev Span (t : Terrain) (m : Map R R) (I J : R.Bundle) (A B : ETape P L) :=
  ∀ X Y : t.Frame L,
    Mor ((plus P m J A).S X 0).obj ((plus P m I B).S Y 0).obj

namespace Span

variable {A B : ETape P L} {m : Map R R} {I J : R.Bundle} (g : Span t m I J A B)

def read (X Y : t.Frame L) (y : (B.S Y 0).Cut) : ((plus P m J A).S X 0).Cut :=
  (((plus P m J A).S X 0).map ((plus P m I B).S Y 0) (g X Y)).pull
    (home P m I B Y 0 y)

def view (X Y : t.Frame L) (p : Nat.Primes) (a b : ℝ)
    (y : Sb (P.reduce p a b (B.S Y 0).obj)) :
    Sb (P.reduce p a b ((plus P m J A).S X 0).obj) :=
  ((P.reduce p a b).map (g X Y)).pull (spot P m I B Y 0 p a b y)

structure Good : Prop where
  res {X X' Y Y'} : Inside X Y → Inside X' Y' → X ≤ X' → Y ≤ Y' →
    g X Y ≫ₐ (plus P m I B).res Y' Y 0 = (plus P m J A).res X' X 0 ≫ₐ g X' Y'
  cross {X X' Y Y' p i a b} : Inside X Y → Inside X' Y' →
    Cross p i X'.val X.val a b → Cross p i Y'.val Y.val a b →
      (P.reduce p a b).map (g X Y) ≫ₐ (plus P m I B).cross p Y' Y 0 a b =
        (plus P m J A).cross p X' X 0 a b ≫ₐ (P.reduce p a b).map (g X' Y')
  fixed {y : Glyph t B} (hy : y.Pure .full) {X Y} (h : Inside X Y) :
    Fixed (plus P m J A) X 0 (g.read X Y (y Y 0))
  backed {y : Glyph t B} (hy : y.Pure .full)
      {ρ c} (hc : y.Backing .full ρ c) :
    ∃ z : J.Cut, J.Clear z ∧ rk z = ρ ∧
      ∀ {X Y}, Inside X Y → g.read X Y (y Y 0) ≤ coeff P m J A X 0 z
  product {x : Glyph t A} {y : Glyph t B} {α β}
      (hx : Uniform x α) (hy : Uniform y β) {X Y} (h : Inside X Y) :
    let U := home P m J A X 0 (x X 0)
    let W := g.read X Y (y Y 0)
    Balance ((1-α) * (1-β)) (1-β) (B.mult * A.mult * X.val.mass) (rk (U ⊔ W)) (rk W)
  window {p} {x : Test t A p} {y : Test t B p} {α β}
      (hx : Local x α) (hy : Local y β) (hy' : Flat y)
      {X Y} (h : Inside X Y) {a b} (hle : a ≤ b) :
    let v := P.place p
    let U := spot P m J A X 0 p a b (x X 0 a b)
    let W := g.view X Y p a b (y Y 0 a b)
    Balance (∫ e, (1-α e) * (1-β e) ∂v.law) (∫ e, 1-β e ∂v.law)
      ((b-a) * (B.mult * A.mult * X.val.mass)) (v.len (U ⊔ W).obj) (v.len W.obj)

/-- Interleaving across strict containments. -/
def Interleave (g' : Span t m J I B A) : Prop :=
  ∀ {X Y Z}, Inside X Y → Inside Y Z →
    g X Y ≫ₐ g' Y Z = (plus P m J A).res Z X 0

end Span

/-- A family of strict spans. -/
abbrev Family (t : Terrain) (m : Map R R) (N : ETape P L → R.Bundle) :=
  ∀ {A B : ETape P L}, A.Valid → B.Valid → Span t m (N A) (N B) A B

structure Family.Good {m : Map R R} {N : ETape P L → R.Bundle}
    (g : Family t m N) : Prop where
  good {A B} (hA : ETape.Valid A) (hB : ETape.Valid B) : (g hA hB).Good
  natural {A A'} (hA : ETape.Valid A) (hA' : ETape.Valid A') (f : Hom A A') :
    ∃ k : Mor (N A).obj (N A').obj, ∀ {B} (hB : ETape.Valid B) {X Y}, Inside X Y →
      g hA hB X Y ≫ₐ k ▷ₐ m.c (B.S Y 0).obj =
        (N B).obj ◁ₐ m.c.map (f.slot X 0) ≫ₐ g hA' hB X Y

/-- Evidence for a fusion system. -/
def Evidence (t : Terrain) (P : PrimePlaces R) (L : ℝ) : Prop :=
  ∃ (m : Map R R) (N : ETape P L → R.Bundle) (g g' : Family t m N),
    m.Strong ∧ (∀ p, m.place (P.place p) = P.place p) ∧
    (∀ {A}, ETape.Valid A → (N A).Neutral ∧ (N A).rank = A.mult) ∧
    g.Good ∧ g'.Good ∧
    ∀ {A B} (hA : ETape.Valid A) (hB : ETape.Valid B),
      (g hA hB).Interleave (g' hB hA)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
