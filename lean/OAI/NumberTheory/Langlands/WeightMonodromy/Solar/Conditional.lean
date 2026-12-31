module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
public import OAI.NumberTheory.Langlands.Tensor.TensorAdelic
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Tensor.ForkAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoreBudgetAPI.Budget
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadConnect
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Homogeneity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.LMS.HaveScreen.ScreenAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.GaussianExtension.ExtensionAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Shelf
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Identity
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Detector
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Kick
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Joint
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Charge
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Daybreak
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Seed.PadFieldProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.SeatsProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Mundane
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Pad
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.LedgerProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.TestProof
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.EN.Tables

/-!
# Putting Solar dependencies together
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread

theorem conditional [ThreadAPI] [ConnectAPI] [HomogeneityAPI] [SplitAPI] [PolygonAPI]
    [SensorAPI] [PictureAPI]
    [Bose.ReadAPI] [Bose.ChordAPI] [Bose.FreshAPI] [Bose.FreshWindowAPI] [Bose.BetaAPI]
    [Tensor.SheetAPI] [Tensor.ForkAPI] [Tensor.WidthAPI] [Tensor.ScoreAPI] [Tensor.ScoreBudgetAPI]
    [LMS.CenterAPI.{0}] [LMS.HaveScreen] [LMS.Stage.GaussianExtension]
    [TradingAPI]
    (a : Tensor.EuclideanAdelic) : ShopAPI := by
  have := Seed.padFieldAPI
  have := ledger_proof a
  have := issue (fun _ => inferInstance)
  have := dock
  have := pad
  have := daybreakAPI
  have := Mundane.mundane
  have := detector
  have := seats
  have := kick
  have := charge
  have := joint
  have := testRoute
  have := optics_proof qb
  exact shop EN.control_finiteKit

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
