module

public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
public import OAI.NumberTheory.Langlands.Fair
public import OAI.NumberTheory.Langlands.SlotsSetup

/-! # Provisioning the ambient arithmetic and horizontal stage at a single closure setting -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

section
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}

/-- Single-floor variant of `DanceFloor`. -/
structure DanceDeck (m : PrimeMotion P G) (close : Bool) : Prop where
  ambient : Ambient R
  form : close = true → R.FormComplete
  optimizer : m.sample.OptimizerLaws
  regular : m.D.sub.Regular
  horiz : (m.horiz close).Good close
  compatible : (m.horiz close).R.Compatible
  translate : m.D.TranslateLaw close

end

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

section
variable (l : t.Label G) (m : PrimeMotion P G) (close : Bool)
local notation "S" => m.D.sub.stage close

/-- Kit of facts about a fair Lie phase. -/
structure Provision : Prop extends Fair l m, DanceDeck m close where
  prices : l.Prices m
  setup : SlotSetup l m.sample
  facts {w f} : l.SlotOK w f → SlotFacts m close l w f
  hor : (S).Horizontal m.sample close
  stage : (S).HasSlots l
  ok {w f} : l.SlotOK w f → ((S).slots l).OK w f
  gok {w f} : l.SlotOK w f → ((S).slots l).GOK w 0 f
  jet {w f} : l.SlotOK w f → (S).HasJet S l m.sample w 0 f
  mover {w f} : l.SlotOK w f → (S).HasMover S l m.sample w 0 f

end

class ProvisionAPI : Prop where
  get
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      [R.NeutralTensor]
      {l : t.Label G} {m : PrimeMotion P G}
      (h : Fair l m) (close : Bool) (form : close = true → R.FormComplete) :
    Provision l m close

variable {l : t.Label G} {m : PrimeMotion P G}

lemma Fair.provision [ProvisionAPI] (h : Fair l m) : Provision l m false :=
  ProvisionAPI.get h false (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup

open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {l : t.Label G} {m : PrimeMotion P G}

lemma provision [ProvisionAPI] [SetupPricesAPI] (h : l.RunSetup m) (close : Bool) :
    Provision l m close :=
  ProvisionAPI.get h.fair close fun _ => h.form

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup
