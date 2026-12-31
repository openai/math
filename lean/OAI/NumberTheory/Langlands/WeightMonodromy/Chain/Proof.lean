module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTransport
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
public import OAI.NumberTheory.Langlands.EN.Em.Lattice
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.API
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
public import OAI.NumberTheory.Langlands.Bose.BetaAPI
public import OAI.NumberTheory.Langlands.Bose.ReadAPI
public import OAI.NumberTheory.Langlands.Bose.Chord
public import OAI.NumberTheory.Langlands.Bose.FreshWindowAPI.FreshWindow
public import OAI.NumberTheory.Langlands.Bose.ScalarAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Reduction
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Price
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Propagation
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Impulse
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ball.Residue

/-!
# Proof of the full-band chain price
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open EN Thread Tensor

set_option backward.isDefEq.respectTransparency.types false in
theorem prove [InputAPI] [OpticAPI] [SheetAPI] [Penalty.Amplify.API]
    [ReadAPI] [ChordAPI] [ScalarAPI] [BetaAPI] [FreshAPI] [FreshWindowAPI]
    [SensorAPI] [PictureAPI]
    {G : Geo finiteKit} [Control G] [Split G] {p : ℕ} [Fact p.Prime]
    {T : Thermal (Cp p)} (C : Thread.Input T G) (r : T.Rated) (Z : Zoom G)
    [EmCore (zoomBank (makeBank C) Z).geo] [FiniteAPI (zoomBank (makeBank C) Z).geo]
    [TapAPI (zoomBank (makeBank C) Z)] [ShadeJoinAPI (zoomBank (makeBank C) Z)]
    [TransportAPI (zoomBank (makeBank C) Z)] [PriceAPI (zoomBank (makeBank C) Z)] :
    FullPrice (zoomBank (makeBank C) Z) p := by
  have := (OpticAPI.zoom C r Z).ok
  apply fullPrice_of_gap (O := zoomOptic C Z)
  intro J w
  obtain ⟨P⟩ := J.stencil
  have := Cup.panelKick
  exact gap_of_impulse w P.valid (P.rules w) (P.impulse w r)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
