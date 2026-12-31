module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.ResealGlow
public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons.SeasonPort
public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons.SeasonMist

/-! # Glowing mint for the step -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Annual.Sound

open Calibration DG

variable {I : Type} {U : UFrame I} [U.CI] {H : I → Heart}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {w : Annual H N}
    [Serre.Available.{0}] [Db.Law] [BUP.Law] [SealLaw]
    [Law.PortCriterion] [Law.Calc] [LocalAPI N]

lemma glows (h : w.Sound) : ∃ (Y : Mint (Heart.step U H)), ∃ t, Y.Glows (w.stage U) t := by
  let s := w.seasons U
  obtain ⟨m,g⟩ := s.wave h.vibrates
  obtain ⟨p,b⟩ := s.boost h.coherent
  exact ⟨_,(Heart.stepTails U H).glows b (s.stage_coherent h.coherent) g
    (s.realizable h.realizable)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Annual.Sound
