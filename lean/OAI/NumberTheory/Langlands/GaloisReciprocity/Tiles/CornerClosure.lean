module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FrameAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FiringProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FrameProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SessionProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerProof
import OAI.NumberTheory.Langlands.EN.PredictionClosure

/-! Closure for the shared frame and fourth-corner API. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

private theorem sorted_input : SortInput where
  contract x y z := Score.d1_contract_add x.l2.l1 y.l2.l1 z.l2.l1
  bounded hx hy := hx.add hy
  dense := by
    intro _ _ x
    exact mem_closure_of_tendsto x.tendsto_clip_symm (.of_forall (fun _ => Score.bounded_clip ..))
  defect h hw hm _ _ _ hx hy := h.defect hw hm hx hy

public theorem frameAPI : FrameAPI := by
  let := EN.predictionResults
  let := projectionBound
  let := sorted_input
  let := sessionKit
  exact frameProof

public theorem cornerAPI : CornerAPI := by
  let := EN.predictionResults
  let := frameAPI
  exact corner_of_frames

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
