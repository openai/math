module

public import OAI.CategoryTheory.Langlands.AmpSolo
public import OAI.NumberTheory.Langlands.Stock.Ensemble
import OAI.NumberTheory.Langlands.AmpBuild
import OAI.NumberTheory.Langlands.Stock.SynthProof
import OAI.NumberTheory.Langlands.Stock.EnsembleProof
import OAI.ArithmeticGeometry.Langlands.ReampClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.Logic.Langlands.RealizationClosure

/-! Closing the stock constructions. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

theorem ampSolo_end : AmpSolo := by
  exact ampSolo

theorem Stock.synth_end : Stock.Synth := by
  have : Reamp.{0} := reamp
  exact Stock.synth

theorem Stock.ensemble_end : Stock.Ensemble := by
  exact Stock.ensemble

end OAI.NumberTheory.Langlands
