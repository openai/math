module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Blows
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Fork
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Away
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits

/-!
# Rotor output on the primal tape

A hot twist (`Fork`): away from a fixed set of places it does nothing,
it preserves a few clear markers and allows latch moves, and (crucially)
it prices winding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections GaloisReciprocity

variable {K : Sky} {S : Static} {R : Arith} [Arith.Ambient R] (k : Seat R K)

/-- Winding cost on the primal tape. Width `b.a`, tape with coefficient `X`. -/
def rate {A : Alphabet} (X : R.Bundle) (φ : S.Cut A → X.Cut) : Rate S K.G A :=
  fun b D d => k.ht X b.a
    (⨆ g, ⨆ t,
      k.slot X b.a (Profile.bar b.lo b.hi (measurableSet_singleton g) (d t)) ⊓
      k.st X b.a (OrderDual.toDual (φ ((D g).ge t))))

variable {I : Type} (M : MountOp S R) (P : Palette S K.G I)

structure OK (t : Fork M.r P.toStock) (C B τ : ℝ) : Prop where
  neutral : t.hot.bundle.Neutral
  same (p : Nat.Primes) (hp : K.good p) :
    SameAt (k.P.place p) (M.r.tile P.Hot) t.hot.bundle (.refl _)
  keep (s : ℝ) : t.core.Clear (M.trait (P.k'.ge s))
  cold (s : ℝ) : t.core.Clear (M.trait (P.cold.ge s))
  latch : t.double.Fits t.double (M.r.iso P.latch).bdlGen
  blows : Blows P (rate k t.core M.trait) (rate k t.full M.trait) C B τ

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
