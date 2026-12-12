module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Gluing

/-!
# InducedLatticeBounds, with asymmetric prescription of parameters

*Arithmetic estimates* §C7 (6518), smooth triangulation.

On active sides (the ones to actually sew), one can also ask to keep
the parameter just on one of the sides of a pair, adjusting its mate
accordingly. For pairs where both parameters must be kept, require
the identification to already be the reversal in these parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Set

local notation "I" => Icc (0:ℝ) 1

def Plan.Care {A : Type} (P : Plan A) (pick : Set P.active) : Prop :=
  ∀ k ∈ pick, P.mate k ∈ pick → EqOn (P.identify k) (fun s => 1-s) I

class AsymmetricGluing : Prop where
  asym {A : Type} [Finite A] (P : Plan A) (pick : Set P.active) (care : P.Care pick) :
    ∃ r : Drawing P, ∀ k ∈ pick, EqOn (r.wind k) id I

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
