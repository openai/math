module

import OAI.NumberTheory.Langlands.UOpsOps
public import OAI.NumberTheory.Langlands.ReelLive
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.RollTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Integral
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra

import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# Arithmetic cost law from the waves
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open HeckeLFunctions
open Wave _root_.MeasureTheory GlobalLanglandsGroup EulerData

variable {K : Type} [Group K] [TopologicalSpace K]


private lemma pole (X : UDual K) :
    (1 : FRep ℂ K).homDim X.rep = X.poleNum := by
  classical
  have h := URep.Class.mult_val X 1
  refine Eq.trans ((UDual.rep_one.symm.trans (1 : UDual K).val.rep_iso).homDim X.val.rep_iso) h

variable [GalCompact K] [Stabilizers K] [FullLocal K]
  [MeasurableSpace K] [Wave K] [Laws K] [Integral K]
  [CharacterLaw K] [EulerBounds K]

theorem atomSpectrum_full (law : SpectralAnalyticTheorem) (X : UDual K) :
    X.dual.toParam.asRat.fullEuler.AtomSpectrum (freq X) X.poleNum := by
  let E : URep.Class (ZF K (.id ℚ)) :=
    (X.dual.val.comp (.snd ..)).comp (ZF.subtype ..)
  have ee : E.toParam = X.dual.toParam.asRat := by simp [E,Param.asRat,UDual.toParam]
  have hz := Laws.spectral.bound X
  rw [← ee]
  refine atomSpectrum_of_trace law (EulerBounds.tempered E) hz (Integral.exists_nat _) ?_
  intro h hd hc
  change E.euler.trace h = _
  rw [← CharacterLaw.formula E h hd hc,Lsub,KF.index,Module.finrank_self,
    Nat.cast_one,one_mul]
  convert Laws.spectral.formula X hd hc using 1
  · congr 1
    funext z
    rw [show z = TimeGroup.incl _ ((ZF.rational K (.id ℚ)).symm z) from rfl,
      TimeGroup.extend_incl]
    simp [E]
  · rw [hz.integral_eq_tsum (hz.integrable_angFT hd hc), pole, add_comm]
    rfl

variable [HaveRestoration] [HaveWave] [HaveTails] [HavePureJump] [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveTheory.{0}]
  [PNT.DiscBound] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
  [StabProjection T.K] [ArtinBound T.K] [Integral T.K]
  [FullLocal T.K] [CharacterLaw T.K] [EulerBounds T.K]
  [HasLoc T.K]

theorem Tower.roll_input (law : SpectralAnalyticTheorem)
    (bridge : ∀ P : Param T.K, P.asRat.fullEuler = P.ratEuler) :
    Roll.Input T.K where
  exists_ready := T.exists_roll
  live h q := by
    refine ⟨freq, records_atoms h q, fun X => ?_⟩
    let Y := X.comp q.proj q.proj_surjective
    have f : freq Y = freq X := (push q).freq_eq _ _ (X.char_comp _ _)
    have a : Y.poleNum = X.poleNum := by
      have e : Y = 1 ↔ X = 1 := by
        rw [← UDual.comp_one _ q.proj_surjective]
        exact (UDual.comp_injective ..).eq_iff
      unfold UDual.poleNum
      split_ifs <;> grind
    have d : Y.dual.toParam = X.dual.toParam.comp q.proj := by
      unfold Y
      rw [← UDual.comp_dual]
      exact URep.Class.toParam_comp X.dual.val q.proj
    rw [← bridge,← d,← f,← a]
    exact atomSpectrum_full law Y

end OAI.NumberTheory.Langlands.FundamentalCurve
