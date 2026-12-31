module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.KernelControl
public import OAI.NumberTheory.Langlands.ED.Mix.HeightKernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ThinSlot
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.JetBeam

/-! # Thin-slot kernel control -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith ED Level _root_.MeasureTheory

variable [Division] [Mix.KernelAPI] [OptimizationAPI]
  [SetupPricesAPI] [HaveAtlas] [LevelSampleAPI] [JetLevelAPI] [SlotJetAPI]
  {B : Base} [B.Valid] [B.R.NeutralTensor]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

theorem kernelControl : T.KernelControl := by
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  have := A.ambient_of_prices
  have hf : false = true → B.R.FormComplete := by simp
  constructor
  · intro L neg t X Y
    have o := (A.forSlots L).good.optimizerLaws
    have c := o.toAction.D_continuous
    have s := o.D_scales
    rw [L.sample_D] at c s
    exact Mix.KernelAPI.usc c s hf t X Y
  · intro U hU ε he
    let L : T.Level := .full
    obtain ⟨q,f,hf₁,m,n,est,sub⟩ := A.thin_lie hU he
    have h := A.forSlots L
    have ht := (A.horizontal (lie q) false hf).toValid
    have ok := A.slot_pull (le_full (lie q)) hf₁ false hf
    have j := h.slotJets.jetInfo 0 (A.horizontal L false hf) ht le_rfl ok
    have beam := j.beam L (lie q) m n
    refine ⟨q,_,_,_,_,beam,est,?_⟩
    intro neg t X Y u d rk slot deg
    refine (Mix.KernelAPI.upper h L.sample_D hf le_rfl ht t X Y 0 ok
      (f := fun _ => d) continuous_const u rk (fun z hz => deg z (sub hz)) slot).trans ?_
    rw [integral_mul_const, ← Profile.mass, mul_add, mul_left_comm _ u,
      mul_div_cancel₀ _ beam.rp.ne', mul_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
