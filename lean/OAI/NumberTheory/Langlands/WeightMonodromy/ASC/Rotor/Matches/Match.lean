module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.OK
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

/-! Link matching winding prices before and after reversal. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R Q : Arith} [Ambient R] [Ambient Q] {G : Type} {K : Sky}

/-- Match plate prices for neutral coefficients of rank 1 along a reversal
and readdressing, with place correspondence on good primes. -/
structure Matches (V : Reel R G) (away : Set (Place R)) (r : Reversal R Q)
    (k : Seat Q K) (f : K.G → G) : Prop where
  places (p) (hp : K.good p) : ∃ v ∈ away, r.Reflects v (k.P.place p)
  price (X : R.Bundle) (neutral : X.Neutral) (one : X.rank = 1)
      (b : Plate) (ok : b.OK) (D : G → ℝ → X.Cut) (d : ℝ → ℝ) :
    k.ht (r.bundle X) b.a
      (⨆ g, ⨆ t,
        k.slot (r.bundle X) b.a (Profile.bar b.lo b.hi (measurableSet_singleton g) (d t)) ⊓
        k.st (r.bundle X) b.a (OrderDual.toDual (r.cut (D (f g) t)))) =
      (V b).price X D d

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
