module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalPennantLiftAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.Fair

/-! # Moving pennant slots -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup

open FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable [R.NeutralTensor]

theorem slots [SetupPricesAPI] [SlotsAPI] [Jet.SetupAPI] (h : l.RunSetup m) :
    SlotTheory .all l m.sample :=
  letI := h.ambient
  (h.toPhase.slotSetup h.full).slots

variable [SetupPricesAPI] [SlotsAPI] [Jet.SetupAPI]

theorem horizontal (h : l.RunSetup m) (close : Bool) :
    (m.D.sub.stage close).Horizontal m.sample close :=
  h.slots.horiz close fun _ => h.form

theorem stageSlots (h : l.RunSetup m) (close : Bool) :
    (m.D.sub.stage close).HasSlots l :=
  h.slots.lift (h.horizontal close).cutExact

theorem ok (h : l.RunSetup m) (close : Bool) {w f} (hf : l.SlotOK w f) :
    ((m.D.sub.stage close).slots l).OK w f :=
  (h.slots.all close (fun _ => h.form)).ok hf

theorem moves (h : l.RunSetup m) (close : Bool) (z : TimeGroup G) (f : Profile G) :
    (m.D.sub.stage close).Moves (m.D.sub.stage close) l (m.D.translate close z) f (f.right z) :=
  h.slots.translate close (fun _ => h.form) z f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable [R.NeutralTensor] [SetupPricesAPI] [RatesAPI] [SlotsAPI] [Jet.SetupAPI]

theorem Fair.liftKit (h : Fair l m) {X : Pennant P L G} (hx : X.Valid l m)
    (close : Bool) (c : close = true → R.FormComplete) : X.LiftKit l m close :=
  letI := h.ambient
  let h' := hx.fair h
  let slots := (h'.toPhase.slotSetup h'.full).slots
  { ready := fun hf =>
      { uses := hx.uses
        neutral := hx.tape.neutral
        ambient := h'.prices.slots
        stage := slots.lift (slots.horiz close c).cutExact
        slotOK := hf
        ok := fun _ =>
          (slots.all close c).ok ((hx.fair_rates h).symm.slotOK ▸ hf.all_width _) }
    slotOK_right := (h.toPhase.slotSetup h.full).slots.right
    translate := fun _ z => slots.translate close c z _ }

end

theorem PennantLiftAPI.of_slots
    [SetupPricesAPI] [RatesAPI] [SlotsAPI] [Jet.SetupAPI] :
    PennantLiftAPI where
  liftKit h _ hx close := h.fair.liftKit hx close fun _ => h.form

end OAI.NumberTheory.Langlands.FundamentalCurve
