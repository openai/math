module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host
public import OAI.NumberTheory.Langlands.BallroomSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.PennantRates
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Host assembly -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.Valid

open ArithmeticIntersections Arith ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}

theorem nonneg [SetupPricesAPI] [PennantAPI] {X : Pennant P L G}
    (hx : X.Valid l m) (h : l.RunSetup m) {f} (hf : l.SlotOK 0 f)
    {w} (hw : f.mass < w + X.shift) :
    (X.slot w f).dNeg 0 = 0 := by
  let := h.ambient
  have ok : X.label.SlotOK (w + X.shift) f :=
    (PennantAPI.facts h hx).slotOK ▸ hf.all_width _
  have n : (X.T w).Neutral :=
    hx.tape.neutral (f.mass_nonneg.trans hw.le)
  apply le_antisymm _ ((X.slot w f).dNeg_nonneg _)
  exact ((X.T w).dNeg_epic _
    ((hx.runSetup h).prices.slots.valid.eval_epic ok hw) 0).trans
    (((X.T w).dNeg_le_dAbs _).trans_eq ((X.T w).neutral_iff_dAbs.mp n))

end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.Valid

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup

open FundamentalCurve Renewal ED

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

variable [DanceFloorAPI] [HeightAPI] [SetupPricesAPI]
  [PennantAPI] [ParadeAPI] [ParadeLiftAPI]

theorem host (h : l.RunSetup m) (hs : s.Valid) : Host l m s where
  setup := h
  valid := hs
  ball := h.ballroom hs
  tip := h.exists_tip 1
  guest hv :=
    ⟨hv, h.ballroom hs, ParadeAPI.facts h hs hv, ParadeLiftAPI.liftKit h hs hv,
      fun hf _ W => (hv.obj W).nonneg h hf⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup
