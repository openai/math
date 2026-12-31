module

public import OAI.NumberTheory.Langlands.Separation.Meso

/-!
# Primitive displacement estimate

For descent, enough to make a single rational automorphism cheap on
dyadic repetitions. The repeat bit length may be a small constant
times the main bit length.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Separation

open Filter

def WeakAt (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
    (s δ a : ℝ) (m : ℕ) : Prop :=
  ∀ k : ℕ, (2:ℝ)^k ≤ a * m →
    ∀ (I J : Type) [Finite I] [Finite J], Nat.card I = 2^m → Nat.card J = 2^(2^k) →
    ∀ g : MatIso (J × I) (J × I),
    ∃ E : C, 0 < len C E ∧
      ∃ F : Score (Sb (copies I E)),
        F.InRange (-1) 1 ∧ s ≤ F.switch ∧
          (F.replicate J).nd2 (g.act (F.replicate J)) ≤ δ

def UniformWeak (p : ClassPred) : Prop :=
  ∃ s > 0, ∀ δ > 0, ∃ a > 0, ∀ᶠ m in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      p C → WeakAt C s δ a m

end OAI.NumberTheory.Langlands.Separation
