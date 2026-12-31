module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# A ladder of radial steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {L : ℝ}

/-- Data; laws include depth bounds using box `B`. -/
structure Ladder (P : PrimePlaces R) (s : Set Nat.Primes) (B : Box L) where
  F : ℝ → R.Bundle
  step (p : Nat.Primes) (u w : ℝ) : Mor (F u).obj (F w).obj

namespace Ladder

variable {P : PrimePlaces R} {s : Set Nat.Primes} {B : Box L} (D : Ladder P s B)

abbrev rise (p) (u w) := (D.F u).map (D.F w) (D.step p u w)

structure Sound : Prop where
  places : P.ValidOn s
  infinite : s.Infinite
  seq {p u v w} : p ∈ s → u ≤ v → v ≤ w →
    D.step p u v ≫ₐ D.step p v w = D.step p u w
  comm {p q u v t w} : p ∈ s → q ∈ s → u ≤ v → u ≤ t → v - u = w - t →
    D.step p u v ≫ₐ D.step q v w = D.step q u t ≫ₐ D.step p t w
  iso {p u w} : p ∈ s → u ≤ w → (D.rise p u w).IsIso
  vanishes {p u w} : p ∈ s → u ≤ w →
    (P.place p).VanishesTo (D.step p u w) (B.lowerDepth p (w-u))
  captures {p u w} : p ∈ s → u ≤ w →
    (P.place p).CapturesLoss (D.step p u w) (B.upperDepth p (w-u))

def Fixed (U : ∀ w, (D.F w).Cut) : Prop :=
  ∀ ⦃p u w⦄, p ∈ s → u ≤ w → (D.rise p u w).push (U u) = U w

abbrev amp (C : R.Bundle) : Ladder P s B where
  F w := C.tensor (D.F w)
  step p u w := C.obj ◁ₐ D.step p u w

end Ladder

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
