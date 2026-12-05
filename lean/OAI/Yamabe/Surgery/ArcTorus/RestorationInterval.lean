module

public import OAI.Yamabe.Surgery.ToricCorner.PitchScale

namespace OAI

/-! The arc twist uses a band in the X cylinder cuff momentum. -/

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ArcTorus

/-- Plateau of restored join cuffs. -/
def plateau (S R : ℝ) : Set ℝ :=
  Set.Icc (ToricCorner.thin R (0.3 * S)) (ToricCorner.thin R (0.2 * S))

/-- Restoration supported in this interval. -/
def activeInterval (S R : ℝ) : Set ℝ :=
  Set.Icc (ToricCorner.thin R (0.45 * S)) (ToricCorner.thin R (0.125 * S))

end Yamabe.Surgery.ArcTorus

end

end

end OAI
