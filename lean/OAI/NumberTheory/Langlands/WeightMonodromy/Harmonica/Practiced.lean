module

public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Lanes
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Orchestra
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.HeightJoint
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.PairStairClosure
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Walk

/-!
# Conditional lane contradiction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT

attribute [local instance] Panel.evalAPI Panel.bookAPI pairStair

public theorem practiced [PNT.DiscBound] (chart : ChartTheorem) (peaks : Peaks) : Frequency.DGeneral :=
  organ CP.mirrors sparsePadding RankMotion.walkTheorem chart peaks orchestra
    (CP.towers CP.linearRD)

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
