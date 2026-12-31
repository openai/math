module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Input

/-!
# Geometry boundary for the Spill obstruction

The proposition `Elevator` asks that each effective input give, with
a fixed constant and at each finite precision, geometry lifting any
recipe palette (with suitable bounds) into the powered setting. Its
labels are to account for Frobenius traces at this precision,
for a cofinite set of primes independent of precision.

Interface goal like `Interp.Interpolate` (at actual periods or under
suitable hypotheses).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime]

/-- Agreement on contacts at good primes. -/
def Repeats (X : Interp.Input ℓ) (good : Set Nat.Primes) (k : ℕ) {K : Sky}
    (M : K.G → Knob (X.ι × X.ι) (ℓ^k)) : Prop :=
  ∀ p ∈ good, K.good p ∧ ∀ g h, Meets K p g h →
    pulse (M g) (M h) = PadicInt.toZModPow k (X.a p 1)

/-- Geometry at one precision. -/
def Story (X : Interp.Input ℓ) (C : ℝ) (good : Set Nat.Primes) (k : ℕ) : Prop :=
  ∃ (K : Sky) (_ : Finite K.G) (S : Static) (H : Climate S)
    (M : K.G → Knob (X.ι × X.ι) (ℓ^k)),
    H.Valid ∧ Repeats X good k M ∧
    ∀ (I : Type) [Fintype I] [Nonempty I]
      (w : Mixing (X.ι × X.ι) (ℓ^k) I) (B τ δ : ℝ),

      let R := w.make M
      let P := R.palette H
      (∀ i, 0 < w.d i) → τ ∈ Set.Icc (10*C) B → R.Frame H B → P.Sound B δ →
        ∃ (F : Surface K S) (E : Engine F P), Powered E C B τ

def Elevator : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Interp.Input ℓ),
    ∃ C, 1 ≤ C ∧ ∃ good ∈ Filter.cofinite, ∀ k, 0 < k → Story X C good k

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
