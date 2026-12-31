module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Dictum
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.DictumProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
import OAI.NumberTheory.Langlands.ED.PencilClosure
import OAI.NumberTheory.Langlands.Base.BaseInputs
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalSlopeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ED.VH.ClosureVH
import OAI.NumberTheory.Langlands.ED.SkewAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.DanceFloorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI

/-! # Exact mixed forms -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections ED
open scoped ED.Standard

/-- Exact mixed degree and tape-form agreement. -/
public theorem finale {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {m : PrimeMotion B.P G} (hm : m.IsLevel) :
    ∃ _ : B.R.NeutralTensor,
      (∃ (t : Tape B.P (1/50)) (l : t.Label G), l.RunSetup m) ∧
      (∀ close, MotionSpectrum m B.scalar close) ∧
      ∀ {L} {t : Tape B.P L} {l : t.Label G}, l.UnitPhase m →
        ∀ close, Dictum l m B.scalar close := by
  obtain ⟨hs,n,_,fm⟩ := B.heightInputs
  let := pencilExtension.{0}
  let := Arith.DeviationAPI.proof
  let := FixedAPI.proof
  let := EvalSlopeAPI.proof
  let := RatesAPI.proof
  let := VH.proof
  let := SkewAPI.proof
  let := SetupPricesAPI.proof
  let := DanceFloorAPI.proof
  let := LevelSetupAPI.proof
  refine ⟨n,hm.exists_runSetup_of_full,hm.motionSpectrum,?_⟩
  intro L t l h close
  have k : l.RunSetup m := ⟨h,inferInstance,inferInstance,fm⟩
  obtain ⟨Q,q,_⟩ := (hm.motionSpectrum close).quaternion
  exact dictum k hs k.floor (FixedAPI.claims B.exists_ec k hs) ⟨Q,q⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
