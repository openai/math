module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Splitting
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SplitInduct
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Detects.RecoverProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.ExtensionPacket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Splitting for completed products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac

open ArithmeticIntersections


open Arith WireSys Tower
open scoped Tower.Build

private theorem detects [Backdrop]
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid] :
    e.Detects A := by
  intro X p hc hp h
  exact e.self.of_sections A hc (Bundle.d_ne_bot.mp hp)
    (((Filter.eventually_ge_atTop (0 : ℝ)).mono (fun w hw => ⟨hw, h w hw⟩)).frequently)

variable [Backdrop] [TowerAPI] [SplitLevelAPI] [ActiveAPI]
  [Transverse.BaseStrongAPI] [Transverse.BaseTailsAPI] [WitnessAPI]
  [BaseDescentAPI] [ClearSplitAPI] [ClearAttainAPI]
  [OptimizationAPI] [FiniteTestAPI]

theorem productSplittingAPI (eff : EffectiveTheorem.{0}) : ProductSplittingAPI where
  split T := T.absolute_of_recovers eff (by
    obtain ⟨A,ha,-⟩ := HaveAtlas.valid T
    intro J _ y e _
    exact Active.Detects.recovers (A := A) (detects e A))

end OAI.NumberTheory.Langlands.FundamentalCurve
