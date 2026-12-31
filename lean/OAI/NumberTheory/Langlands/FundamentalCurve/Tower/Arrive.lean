module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Port
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Cohomology
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow.Shadow
import OAI.NumberTheory.Langlands.HeckeLFunctions.Detection.ManyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ToSt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.NewAnchors
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FC
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StableSpine
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.Active

/-! Activation for carrier heights (P3). -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions Detection Carrier ED Forms TopologicalSpace
open scoped ED.Standard Forms.Actual FCScalar

attribute [local instance] HaveCompact.proved HaveShadow.proved HaveHarmonic.proved
attribute [local instance] HaveWireTransition.proved ProductLawsAPI.proved

local notation "lvl " t:max => topLevel t

variable {B : Base} [B.Valid] (T : Tower B) [T.Valid]

/-- Carrier results in all powers. -/
theorem carrierHeights :
    ∃ u : Aim (dock (lvl T).harmonic), (∀ x, u x = (lvl T).unStable x) ∧
      ∀ {n : ℕ}, 0 < n → Harbor (lvl T).metering u n := by
  let L := lvl T
  have := L.stable_spine
  have := L.hasToSt_spine
  have := L.stableHeight_spine
  have : SeparableSpace L.harmonic := T.heightSpectrum.separable L
  let o := T.choral.encore.retained.some
  exact ⟨L.stableEquiv, fun _ => rfl, fun hn =>
    port hn (manyPower_spine hn) L.anchors_spine
      (T.choral.power o).plays.stack.enabled.moves⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
