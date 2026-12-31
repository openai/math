module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RowSong
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PanelRow
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.RunAtlas
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveAria.PairingClosureAria
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMatch.WireMatch
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.HostSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED
open ArithmeticIntersections

attribute [local instance]
  HaveAria.proved HaveMatch.proved HaveAtlas.proved BaseFormCompleteAPI.proved
  HaveSpot.proved HaveWindowDepth.proved SetupPricesAPI.proof
  FixedAPI.proof DanceFloorAPI.proof PennantAPI.proof ParadeAPI.proof ParadeLiftAPI.proof
  heightAPI

public theorem HaveLieRow.proved [Division] [Division.Laws] [PencilExtension.{0}] :
    HaveLieRow := by
  constructor
  intro B _ _ T _ q p v
  obtain ⟨A, _, _⟩ := HaveAtlas.valid T
  have run := A.runSetup q
  have host := run.host B.heightScalar_valid
  have fixed := FixedAPI.claims B.exists_ec run B.heightScalar_valid
  exact Tower.Level.row_of_parade host fixed (by rw [A.uses]; trivial) v

end OAI.NumberTheory.Langlands.FundamentalCurve
