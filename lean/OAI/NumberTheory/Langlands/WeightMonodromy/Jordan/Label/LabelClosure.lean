module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.PanelPermit
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Through
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.PackingClosure

/-!
# Closure of Jordan two-scale incidence theorem

See `Through` theorem `Label.through`
for the proof taking its dependencies explicitly.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label

open ArithmeticGeometry.Langlands

public theorem closure : Admits PanelPermit := by
  have := waveReady
  have := Sparse.packingAPI
  have := Panel.bookAPI
  apply through WaveReady.wild (Sparse.sparse WaveReady.incidence)
  intro Ω _ _ b
  exact b.panel.sparse_left sparsePadding

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
