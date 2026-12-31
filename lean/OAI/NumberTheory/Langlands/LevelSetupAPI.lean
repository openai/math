module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! # Getting multiplier-one setups at Lie levels -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class LevelSetupAPI : Prop where
  normalize
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      [R.Full] (h : l.Phase m) (hf : t.Full) :
    ∃ (t' : Tape P L) (l' : t'.Label G), t'.uses = t.uses ∧ l'.UnitPhase m

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} {P : PrimePlaces R} {m : PrimeMotion P G}
variable [LevelSetupAPI] [R.Full]

theorem exists_unitPhase (h : m.IsLevel) :
    ∃ (t : Tape P (1/50)) (l : t.Label G), l.UnitPhase m := by
  obtain ⟨_,_,hf,hp⟩ := h.exists_witness
  obtain ⟨t,l,_,k⟩ := LevelSetupAPI.normalize hp hf
  exact ⟨t,l,k⟩

theorem exists_runSetup_of_full [R.Trimmed] [R.FormComplete] (h : m.IsLevel) :
    ∃ (t : Tape P (1/50)) (l : t.Label G), l.RunSetup m := by
  obtain ⟨t,l,p⟩ := h.exists_unitPhase
  exact ⟨t,l,p,inferInstance,inferInstance,inferInstance⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
