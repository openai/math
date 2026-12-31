module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Deeper
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Calibrate
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab.Polar
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.ArithmeticGeometry.Langlands.SparseClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionClosure
import OAI.NumberTheory.Langlands.Panel.Session.SessionFrameClosure
import OAI.NumberTheory.Langlands.Tile.CrossClosure

/-! Assembly: generic divisibility, core theorem with separators. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands

attribute [local instance] Panel.bookAPI Panel.Session.api Panel.Session.moves
  Panel.Session.frameAPI

public theorem run [WaveReady] [PNT.Chebotarev] [PNT.DiscBound] : DeepAPI := by
  obtain ⟨_,_,cross⟩ := Tile.cross_estimate.{0}
  exact deep_of_empty (fun l => l.false sparsePadding cross)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
