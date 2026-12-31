module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Instruments
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Yearbook

/-!
# Winding a wire on a word

Given a charged word and a wire that can be identified with that word,
we get a tariff on the wire, with literal payments. The simplest case is
when the wire **is** the word. Another example: a product of wires of two
words using different slots, using the grading multiplication.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Pillar Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {U : UFrame I}
  {W : ℝ}

structure Bobbin (X : Cord (desk U h W)) (A : I → Tokens) where
  m : ∀ i, Mor (X.wire i) (M.V i (A i))

namespace Bobbin
variable {X : Cord (desk U h W)} {A : I → Tokens}
variable (w : Bobbin X A)

def Iso := ∀ᶠ i in U.f, (w.m i).IsIso

def wind (P : Receipt h A) : X.Cut :=
  fun i => (h i).c.comap (w.m i) (P i)

def unwind (P : X.Cut) : Receipt h A :=
  fun i => (h i).c.map (w.m i) (P i)

variable {book : Books h.gears} {S T : Type*}
variable (z : Booklet h book S) (e : U.Epoch)

/-- Tariff using the specified map on sites before reading the booklet. -/
def arm (φ : S → T) : Tariff T X :=
  ⟨fun f => w.wind ((z.panel e (f ∘ φ)).on A)⟩

/-- Conditions for use: gear on; valid booklet charge; coin alignment. -/
structure Mounted : Prop where
  desk : (desk U h W).Open
  iso : w.Iso
  use : z.Uses e W A
  coin : ∀ᶠ i in U.f, (Iris.desk U h W).scale i * X.unit i = (z.coin U A).unit i

def Charges (a : S → ℝ) (P : X.Cut) :=
  z.Charges e A a (w.unwind P)

end Bobbin

/-- Straight mounting. -/
abbrev straight (U : UFrame I) (h : Holders p) (W : ℝ) (A : I → Tokens) (u : I → ℝ) :
    Bobbin (word U h W A u) A :=
  ⟨fun _ => aid _⟩

/-- Join mounting. -/
abbrev stitched (U : UFrame I) (h : Holders p) (W : ℝ) (A B C : I → Tokens) (u v : I → ℝ) :
    Bobbin (word U h W A u * word U h W B v) C :=
  ⟨fun i => (M.book i).mul (A i) (B i) (C i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
