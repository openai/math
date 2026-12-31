module

public import OAI.NumberTheory.Langlands.WeightMonodromy.J
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Normalize
import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Display
import OAI.NumberTheory.Langlands.Panel.Session.SessionFrameClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.Tile.CrossClosure

/-! Twin comparisons closure. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open ArithmeticGeometry.Langlands

variable [PNT.DiscBound] [WaveReady]

open Panel in
private theorem goal : Twin.Goal :=
  have := Session.frameAPI
  have := Session.api
  have := Session.moves
  have := bookAPI
  have := evalAPI
  have : Twin.Record.TileAPI := ⟨Tile.twin_estimate.imp fun _ => And.right⟩
  Twin.goal Vertical.api sparsePadding

variable [PNT.FrobeniusDensity]

public theorem jTests : JTests := by
  exact goal.jTests

public theorem rankJ : RankJ := by
  exact goal.rank

public theorem gram : Gram := by
  exact goal.gram

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
