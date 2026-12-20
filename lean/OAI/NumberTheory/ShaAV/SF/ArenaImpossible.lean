module

public import OAI.NumberTheory.ShaAV.SF.Switches
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits

def ArenaV.HasKit {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K] (B : ArenaV u K) :=
  ∀ sp : Spectator, Nonempty (Jets.MatrixKitV ({ sp with K, arena := B } : ActDataV u))

class ArenaTheory : Prop where
  limit : ∃ C : ℝ, ∀ u : ParamV, C ≤ u.L →
    ∀ (K : Amb) [NumberField K] [IsGalois ℚ K] (B : ArenaV u K),
      B.HasKit → ∀ q : B.Offsets, ¬ B.Prepared q

end OAI.NumberTheory.ShaFiniteness
