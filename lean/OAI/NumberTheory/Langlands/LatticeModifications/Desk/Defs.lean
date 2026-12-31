module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.CanBound

/-!
# Symbolic support certificates

P4 chern/charge/wall. Finite syntax: a `Script` lists formulas in differential
symbols on effective supports covering a scalar carrier. We give rules certifying
compatibility on overlaps within the finite test. Soundness, comparison, and
cost conclusions separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Collapse Lab

/-- Data of a finite-dimensional symbolic calculation. `E` is the effective
vertical monoid, `v` gives the label vector of its **relaxation**. -/
structure Desk where
  ι : Type
  [fin : Finite ι]
  E : Type
  [add : AddCommMonoid E]
  v : E → ι → ℝ
  top : E
  dom_top (d : E) : Dom d top
  /-- Pairs with disjoint support -/
  apart : E → E → Prop
  /-- Line trivial on the support -/
  trivialOn : E → (ι → ℝ) → Prop

attribute [instance] Desk.fin Desk.add

namespace Desk

variable (P : Desk)

abbrev Poly := MvPolynomial P.ι ℂ

/-- The linear differential symbol in direction `h`. -/
def deriv (h : P.ι → ℝ) : P.Poly := Euler.dir (rc h)

/-- `ZeroOn r A`: certificate that differential symbol `A` vanishes on
joint support `r`. -/
inductive ZeroOn : List P.E → P.Poly → Prop
  | zero (r) : ZeroOn r 0
  | add {r b c} (hb : ZeroOn r b) (hc : ZeroOn r c) : ZeroOn r (b + c)
  | mul {r b} (hb : ZeroOn r b) (c) : ZeroOn r (c * b)
  | line {d h} : P.trivialOn d h → ZeroOn [d] (P.deriv h)
  | empty (a) : ZeroOn [0] a
  | apart {d e} : P.apart d e → ∀ a, ZeroOn [d,e] a
  | mono {r r' a} (i : ∀ d ∈ r, ∃ d' ∈ r', Dom d' d) : ZeroOn r a → ZeroOn r' a
  | cover {r d e a} (h : ∃ g ∈ r, Dom g (d + e)) :
      ZeroOn (d :: r) a → ZeroOn (e :: r) a → ZeroOn r a
  | factor {r d a} : ZeroOn (d :: r) a → ZeroOn r (P.deriv (P.v d) * a)

/-- Piecewise polynomial measurement formula (raw syntax). -/
abbrev Script := List (P.E × P.Poly)

/-- Single global formula. -/
def whole (a : P.Poly) : P.Script := [(P.top, a)]

/-- A sound script covers the scalar support and its local formulas
agree on overlaps. -/
structure Sound (s : P.Script) : Prop where
  cover : Dom P.top (s.map Prod.fst).sum
  overlap {d e : P.E} {a b : P.Poly} : (d,a) ∈ s → (e,b) ∈ s → P.ZeroOn [d,e] (a - b)

/-- Certificate that two measurements agree. -/
def Agree (s t : P.Script) :=
  ∀ ⦃d e : P.E⦄ ⦃a b : P.Poly⦄, (d,a) ∈ s → (e,b) ∈ t → P.ZeroOn [d,e] (a - b)

/-- More generally that `s = t + z•w`. -/
def Blend (s t : P.Script) (z : ℂ) (w : P.Script) :=
  ∀ ⦃d e g : P.E⦄ ⦃a b c : P.Poly⦄, (d,a) ∈ s → (e,b) ∈ t → (g,c) ∈ w →
    P.ZeroOn [d,e,g] (a - (b + z • c))

/-- More precisely two formulas differ by expressions involving a global
vertical derivative if they agree after subtracting a single global polynomial
in this ideal from the first formula. -/
def vertical : Ideal P.Poly := Ideal.span (Set.range fun d => P.deriv (P.v d))

def Cong (s t : P.Script) :=
  ∃ a ∈ P.vertical, P.Blend s t 1 (P.whole a)

/-- Certificate for a single formula on a joint support. -/
def Formula (s : P.Script) (r : List P.E) (a : P.Poly) :=
  ∀ ⦃d b⦄, (d,b) ∈ s → P.ZeroOn (d :: r) (b - a)

/-- Symbolic certificate that the measurement admits a `CanBound` tree. -/
inductive Budget (s : P.Script) (j : ℕ) (c : ℝ) (pay : Set P.E) :
    List P.E → Set (P.ι → ℝ) → ℕ → Prop
  | leaf {r free dep a} (cost : Cost free j a c) (eq : P.Formula s r a) :
      Budget s j c pay r free dep
  | cover {r free dep d e} (dom : ∃ g ∈ r, Dom g (d + e))
      (left : Budget s j c pay (d :: r) free dep)
      (right : Budget s j c pay (e :: r) free dep) :
      Budget s j c pay r free dep
  | spend {r free dep d} (h : d ∈ pay)
      (overlap : Budget s j c pay (d :: r) free dep)
      (paid : Budget s j c pay r (insert (P.v d) free) dep) :
      Budget s j c pay r free (dep + 1)

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications
