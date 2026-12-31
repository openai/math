module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Platform
import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Approximation
import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.AccessProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.CommonProof
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.HorizontalAPI.HorizontalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.Transverse.StableClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Good.Bare

/-! Closure theorem for the platform. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical

attribute [local instance]
  HasWireExtensions.proved HasWireRealizations.proved
  GoodModelAPI.proved BasedLifts.proved BasedUniqueAPI.proved BasedTestAPI.proved
  ProductLawsAPI.proved ActiveAPI.proved InsertionAPI.proved SecantAPI.proved
  TowerCompletionAPI.proved LevelCoverAPI.proved HorizontalAPI.proved
  HaveCompact.proved HavePointCore.proved

public theorem platform {B : Base} [B.R.NeutralTensor] [B.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K] :
    Platform T := by
  have surface : SurfaceTheorem T := Vertical.surface T
  have : AccessKit := {
    unary L := L.horiz_good false
    incl L := L.quotient.sub_le
    generates d _ _ y L := (d.scene y L .bare).good.bare_formGenerates
  }
  have good (L : T.Level) : (H L).Good false := AccessKit.unary L
  have morning (L : T.Level) : Morning L := {
    valid := (good L).toValid
    law := L.scales.translate (good L).toValid
    ext := L.quotient.comp_le
    scores := L.selectionResult.scores
    denoms := L.selectionResult.denoms
    contact := L.selectionResult.contact
    compact := inferInstance
  }
  have stable := Transverse.base_stable B
  have doorway {D : Family T} (d : D.Good) : Access D := access d surface
  exact {
    surface := surface
    product := inferInstance
    horizontal := good
    morning := morning
    scene _ d := ⟨refinement d, doorway d, common stable (fun L => (morning L).valid) d⟩
    mosaic _ := Mosaic.exists_mosaic
    day hn _ d L M :=
      ⟨Fan.Chart.exists_chart hn, daylight (morning L) d (doorway d) hn M⟩
    independent ht h k := (morning _).independent ht h k
  }

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
