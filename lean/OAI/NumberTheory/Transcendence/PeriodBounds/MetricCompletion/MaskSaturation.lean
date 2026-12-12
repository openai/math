module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.RestrictedStates

/-!
# Saturation for mask restriction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

lemma saturated_loft (C : PriceSystem ι) (S : Mask (Safe C.mood)) :
    Saturated (MaskedCompletion C S) :=
  (gallery C).saturated_deck S (lobby C) S (fun _ => id) (fun _ => .refl _)

-- Pattern with m separate to assist unification for the deck (mask
-- parameter may not reference the furnace).
instance (m : ValuedScale ι) (s : _) (p : _) (M : Mask (Safe m)) :
    Saturated (Deck.troupe M (CoreState (R := Safe m)
      (AuxiliaryCompletion (no_index ⟨m,s,p⟩) M))) :=
  saturated_loft ⟨m,s,p⟩ M

instance (m : ValuedScale ι) (s : _) (p : _) :
    Saturated (CoreState (R := Safe m)
      (AuxiliaryCompletion (no_index ⟨m,s,p⟩) (Mask.all (Safe m)))) where
  split {A B} := Saturated.split (X := MaskedCompletion ⟨m,s,p⟩ (Mask.all _))
    (A := ⟨A,trivial⟩) (B := ⟨B,trivial⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds
