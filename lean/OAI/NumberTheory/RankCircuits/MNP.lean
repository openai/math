module

public import OAI.NumberTheory.RankCircuits.Ports
public import OAI.NumberTheory.RankCircuits.Modular.Comparison
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

namespace Modular

open OAI.NumberTheory.Transcendence.Tensor

/-- A price respects modular comparison. -/
def Respects {S : Type} {W : Finset S → ℝ} (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) : Prop :=
  ∀ {X Y : Type} [Finite X] [Finite Y] {L : Layout S X} {t : X → ℚ}
    {M : Layout S Y} {u : Y → ℚ}, Comparison L t M u → P.val L t ≤ P.val M u

open scoped Classical in
/-- The admissible tables are the pair widths of prices respecting
modular comparison. -/
def Distances : TableClass :=
  fun S _ d => ∃ (W : Finset S → ℝ) (P : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)),
    Respects P ∧ ∀ x y, d x y = W {x,y}

end Modular

/-- The modular nonexpansion condition. -/
def MNP : Prop := NoPorts Modular.Distances

end OAI.NumberTheory.RankCircuits
