module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordWard
import OAI.NumberTheory.Langlands.Recording.HasDy
import OAI.NumberTheory.Langlands.Recording.HasShear
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.PolarWard

/-! Closure Ward. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

public theorem polarWard : Ward := by
  exact @ward Recording.HasDy.proved Recording.HasShear.proved

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
