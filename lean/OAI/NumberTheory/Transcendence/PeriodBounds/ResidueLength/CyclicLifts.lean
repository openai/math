module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.StepComparison

/-!
# Cyclic lifts

For *Arithmetic estimates* §K2, *p-adic Schanuel* bottom operands, and the comparison for steps in
recentering. An exact sequence in a section chart. The departure
from products on addition and subtraction is controlled by a
bit per cyclic generator. We spell out the corrections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

section
variable [Digit]

/-- Cyclic coordinates. -/
structure CyclicCoordinates (Q : Type) [AddCommGroup Q] where
  Ix : Type
  [fin : Fintype Ix]
  [deq : DecidableEq Ix]
  n : Ix → ℕ
  roll : Q ≃+ (∀ i, DigitRing (n i))

namespace CyclicCoordinates

attribute [instance] fin deq

variable {Q X K : Type} [AddCommGroup Q] (D : CyclicCoordinates Q)

abbrev size : ℕ := Fintype.card D.Ix

def gen (i : D.Ix) : Q := D.roll.symm (Pi.single i 1)

variable [AddCommGroup X] (u : D.Ix → X)

/-- Lifts of the cyclic generators. -/
def Lifts (p : X →+ Q) : Prop :=
  ∀ i, p (u i) = D.gen i

def sumUp (q : Q) : X :=
  ∑ i, (D.roll q i).val • u i

/-- The section in a chart is formed with these least nonnegative coefficients. -/
def Rolls [Zero K] (e : X ≃ Q × K) : Prop :=
  ∀ q, e.symm (q,0) = D.sumUp u q

def tip (c : D.Ix → Bool) : X :=
  ∑ i, if c i then (Digit.val ^ D.n i) • u i else 0

/-- Carry bits on addition. Borrow for y−x term is carry on (y−x)+x. -/
def bits (q r : Q) (i : D.Ix) : Bool :=
  decide ((D.roll (q+r) i).val ≠ (D.roll q i).val + (D.roll r i).val)

variable [AddCommGroup K] {e : X ≃ Q × K}

/-- Explicit correction formulas. -/
structure Formula (e : X ≃ Q × K) (g : GoodChart e) : Prop where
  add (x y : X) :
    e (x+y) - e x - e y = e (D.tip u (D.bits (g.proj x) (g.proj y)))
  sub (x y : X) :
    e y - e x - e (y-x) = e (D.tip u (D.bits (g.proj (y-x)) (g.proj x)))
  byte : (carrySet e).ncard ≤ 2 ^ D.size

variable {Y : Type} [AddCommGroup Y]

def left (f : X ≃ Y) (p : X × X) := f (p.2 - p.1)
def right (f : X ≃ Y) (p : X × X) := f p.2 - f p.1
def debt (f : X ≃ Y) (p : X × X) := right f p - left f p
def joint (f : X ≃ Y) (p : X × X) := (left f p, right f p)

structure Woven (s : X × X → Y) : Prop where
  pair : Function.Bijective (fun p : X × X => (s p, p.1))
  card (y) : Nat.card {p : X × X // s p = y} = Nat.card X

/-- Consequences for the two subtractions. The possible corrections
in either direction are indexed by one small set, so each determines
the other up to at most the cardinality of that set.
Shannon entropies of statistics of a uniform random input.
Conditional entropies displayed as a difference. -/
structure CarryBound [Alphabet X] (f : X ≃ Y) : Prop where
  one : Woven (left f)
  two : Woven (right f)
  span : ∀ p, debt f p ∈ carrySet f
  correction : shannon (debt f) ≤ width ↥(carrySet f)
  first : shannon (joint f) - shannon (left f) ≤ shannon (debt f)
  second : shannon (joint f) - shannon (right f) ≤ shannon (debt f)

end CyclicCoordinates
end

namespace CyclicCoordinates

/-- Cyclic section formulas and entropy bounds.
Arbitrary number of cyclic summands (not necessarily minimal).
Holds already before replica or macro-normalization. -/
class Claims : Prop where
  lifts [Digit] {Q X : Type} [AddCommGroup Q] [AddCommGroup X]
    (D : CyclicCoordinates Q) (p : X →+ Q) (hp : Function.Surjective p) :
    ∃ u : D.Ix → X, D.Lifts u p
  forms [Digit] {Q X K : Type} [AddCommGroup Q] [AddCommGroup X] [AddCommGroup K]
    (D : CyclicCoordinates Q) {e : X ≃ Q × K} (g : GoodChart e)
    (u : D.Ix → X) (hu : D.Lifts u g.proj) :
    ∃ (e' : X ≃ Q × K) (g' : GoodChart e'),
      g'.incl = g.incl ∧ g'.proj = g.proj ∧ D.Rolls u e'
  formula [Digit] {Q X K : Type} [AddCommGroup Q] [AddCommGroup X] [AddCommGroup K]
    (D : CyclicCoordinates Q) {e : X ≃ Q × K} (g : GoodChart e)
    (u : D.Ix → X) (hu : D.Rolls u e) :
    D.Formula u e g
  spill [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X] (f : X ≃ Y) :
    CarryBound f
  size_bound [Digit] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X] (f : X ≃ Y)
      {m : ℕ} (h : (carrySet f).ncard ≤ 2 ^ m) :
    width ↥(carrySet f) ≤ m * Real.log 2

end CyclicCoordinates

end OAI.NumberTheory.Transcendence.PeriodBounds
