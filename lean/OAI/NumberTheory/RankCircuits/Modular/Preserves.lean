module
public import OAI.NumberTheory.RankCircuits.MNP

/-!
# Modular prices on possibly infinite site sets

`Preserves p` means pulling the price back to any finite set gives
a price respecting modular comparison. This form is convenient for
compactness arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

def Preserves {S : Type} {W : Finset S → ℝ} (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) : Prop :=
  ∀ {I : Type} [Finite I] (f : I → S)
    {X Y : Type} [Finite X] [Finite Y] {L : Layout I X} {t : X → ℚ}
    {M : Layout I Y} {u : Y → ℚ},
    Comparison L t M u → p.val (L.map f) t ≤ p.val (M.map f) u

end OAI.NumberTheory.RankCircuits.Modular
