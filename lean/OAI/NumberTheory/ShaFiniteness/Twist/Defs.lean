module

public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.ShaFiniteness.Pad.Defs

/-!
# Twisting by cocycles

We stay with the cocycle presentation of Sha throughout; for example,
instead of a rational divisor on a torsor we can use points on the
original curve permuted under a twisted action. The action to translate
a point by a curve point is simply addition on `Pt`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits.EC

/-- A cocycle with twisted fixed points everywhere locally. -/
structure Twist (E : Geo) where
  coc : AutC → Pt
  coc_mul (g h) : coc (g * h) = coc g + E.auto g (coc h)
  coc_alg (g) : coc g ∈ Algebraic E
  smooth : ∃ K : Amb, NumberField K ∧ ∀ g, Fixes g K → coc g = 0
  ctr {p : Nat.Primes} : Pad p → Pt
  cov {p} (e : Pad p) (g) : E.auto g (ctr (g.trans e)) + coc g = ctr e
  fix {p} (e : Pad p) (g) (h : Fixes g (padQ e)) : E.auto g (ctr e) + coc g = ctr e
  atInfinity : ∃ P : Pt, ∀ g : AutC, (∀ x : ℝ, g x = x) → E.auto g P + coc g = P

namespace Twist
variable {E : Geo} (T : Twist E)

/-- The twisted action. -/
def twist (g : AutC) (P : Pt) : Pt := E.auto g P + T.coc g

/-- Fixed by the twisted action over K. -/
def Defined (K : Amb) (P : Pt) : Prop := ∀ g, Fixes g K → T.twist g P = P

def Killed (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

/-- Every twisted orbit that fits in a finite set yields a lower
bound on the size of the set. -/
def Hard (r : ℝ) : Prop :=
  ∀ (P : Pt) (S : Finset Pt), (∀ g, T.twist g P ∈ S) → r ≤ S.card

/-- Field of definition over K. -/
def field (K : Amb) (P : Pt) : Amb :=
  ⨅ (L : Amb) (_ : K ≤ L) (_ : T.Defined L P), L

end Twist
end OAI.NumberTheory.ShaFiniteness
