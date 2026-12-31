module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.OK
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input

/-!
# Rotor target

Intermediate interface in the ASC interpolation proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections GaloisReciprocity

/-- For every admissible mixer on these marker actions, supply a working fork. -/
def Equipped {K : Sky} {S : Static} {R : Arith} [Arith.Ambient R]
    {Y : Type} [Finite Y] {Q : ℕ} [NeZero Q] (k : Seat R K)
    (M : MountOp S R) (c : Climate S) (m : K.G → Knob Y Q) (C : ℝ) : Prop :=
  ∀ (I : Type) [Finite I] [Nonempty I] (w : Mixing Y Q I) (_ : ∀ i, 0 < w.d i)
    (B τ : ℝ), 1 ≤ B → 0 < τ → (w.make m).Frame c B →
    ∃ t, OK k M ((w.make m).palette c) t C B τ

/-- Given the P7 interpolation input, find sky, seat, passive climate etc.
whose rotor is equipped for all recipe choices. The winding constant and
good primes are uniform over all precisions and choices. Parameterized
by desired extra geometry (on arithmetic, sky and seat). -/
def Lifts [PeriodRings] (Geo : ∀ {R K}, Seat R K → Prop) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Interp.Input ℓ),
    ∃ C ≥ (1 : ℝ), ∃ good : Set Nat.Primes, good ∈ Filter.cofinite ∧
      ∀ n : ℕ, 0 < n →
      ∃ (K : Sky) (S : Static) (R : Arith) (_ : Arith.Ambient R)
        (k : Seat R K) (M : MountOp S R) (c : Climate S)
        (m : K.G → Knob (X.ι × X.ι) (ℓ ^ n)),
        Finite K.G ∧ SkyBound K C ∧ Geo k ∧ M.Valid ∧ c.Valid ∧
        (∀ p ∈ good, K.good p ∧
          ∀ g h : K.G, (∃ z, g = h * (z * K.frob p * z⁻¹)) →
            pulse (m g) (m h) = PadicInt.toZModPow n (X.a p 1)) ∧
        Equipped k M c m C

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
