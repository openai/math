module

public import OAI.NumberTheory.Langlands.AbelArray
public import OAI.NumberTheory.Langlands.Separation.Words

/-!
# Mesoscopic input condition for tuning

Variant of the conclusion in Paper 1 `measurements:lem:meso`. No requirement
that the auxiliary rank equal 1. This alternative starting condition for the
Gaussian flags theorem allows constructing a separating arithmetic via the
Kraft upgrade.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.Separation

abbrev ClassPred := ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], Prop

abbrev Gate (L n : ℕ) := MatIso (Words L n) (Words L n)

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]

abbrev WordScore (L n : ℕ) (E : C) := Score (Sb (copies (Words L n) E))

/-- Normalized displacement exchanging slot i with a fresh copy. -/
def slotSwitch {L m : ℕ} {E : C} (F : WordScore L m E) (i : Fin m) : ℝ :=
  (F.replicate (Bits L)).nd2 (F.tile (exchange (Bits L) i))

variable [QLinear C]

structure MesoFlag {L m : ℕ} {E : C} (γ H c ε : ℝ)
    (s : Finset (Gate L m)) (F : WordScore L m E) : Prop where
  range : F.InRange (-H) H
  switch : γ ≤ F.switch
  slots : ∑ i, slotSwitch F i ^ 2 ≤ c
  motion : ∀ g ∈ s, F.nd2 (g.act F) ≤ ε

variable (C)

def MesoAt (γ H c : ℝ) (m t L : ℕ) (ε : ℝ) : Prop :=
  ∀ s : Finset (Gate L m), s.card ≤ t →
    ∃ E : C, ∃ F : WordScore L m E, 0 < len C E ∧ MesoFlag γ H c ε s F

def UniformMeso (P : ClassPred) : Prop :=
  ∃ γ > 0, ∃ H c : ℝ, ∀ m > 0, ∀ t, ∀ ε > 0, ∀ᶠ L in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → MesoAt C γ H c m t L ε

end OAI.NumberTheory.Langlands.Separation
