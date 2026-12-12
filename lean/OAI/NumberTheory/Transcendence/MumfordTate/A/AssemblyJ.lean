module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AssemblyA
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmJInputs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorJet
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorUnram
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorDigits

/-! # Assembling the inputs to Theorem J -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Deep Groups Effective Anchor FiniteGal

theorem AlgorithmJInputs.assemblyStep
    [SysTheory] [RichModels] [Toolkit] [FiniteGamma] [ComparingModels]
    [SemiF] [RegularMu] [RatGenMHS] [PPDenomAll] [Arith.Local.UnramAlgorithm]
    [EtCellPBC.{0}] [SmoothGeneric] [CellAPI] [GeomAPI] [SchAPI]
    [Spread.BasicFacts.{0}] [E.OracleToolkit] :
    AlgorithmJInputs where
  inputs pp _ := by
    have := RichModels.rich pp
    have := ComparingModels.geo pp
    have := PPDenomAll.denom pp
    refine ⟨components pp, sysReduction pp _ ?_, adapted pp, Jet.algorithm pp pp.realGeo.deRham⟩
    eff_intro' K m X hx ρ hρ
    eff_obtain e he := (can_extractor pp) K m X hx
    · eff
    · eff
    · eff
    eff_split
    · eff_apply Anchor.rhoData K m pp X e he ρ hρ <;> eff
    · eff_apply can_unram K m pp X e he ρ hρ <;> eff

end OAI.NumberTheory.Transcendence.MumfordTate
