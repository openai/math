module

public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.MixedTate.Joint.Kummer
import OAI.NumberTheory.Transcendence.MixedTate.Joint.KummerBasic
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! Kummer objects as 1-motives, implying logField ≤ F1. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

class OneKummerTheory : Prop where
  motive {z : ℂ} : z ∈ logSpace → OneMotivicGenerators (kummer z)

variable [OneKummerTheory]

theorem isOneMotivic_kummer {z : ℂ} (h : z ∈ logSpace) : IsOneMotivic (kummer z) :=
  .of (OneKummerTheory.motive h)

theorem isOneMotivic_tate : IsOneMotivic hTate :=
  IsOneMotivic.tensorClosed.subquotient (isOneMotivic_kummer (zero_mem _)) <|
    .of_mono (kummer_standard 0).sub (kummer_standard 0).monic

theorem mem_R1_log {z : ℂ} (h : z ∈ logSpace) : z ∈ R1 :=
  RSys.Pred.mem_periodRing (p := @IsOneMotivic) (isOneMotivic_kummer h) 0 1

theorem logField_le_F1 : logField ≤ F1 :=
  logField_le.mpr (fun _ h => IsOneMotivic.periodRing_le_periodField (mem_R1_log h))

end OAI.NumberTheory.Transcendence.MixedTate
