module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Theorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Gate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Harvest
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Finish
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.FeeExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RadMask
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Localized

/-!
# Stability theorem (modulo jet and other upstream results)
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {C : R.Bundle} {Y : C.Cut}
variable [T2Space G] [SecondCountableTopology G] [Ambient R]

private lemma player [SetupAPI] [KernelAPI] (jets : PhaseTheorem)
    (h : r.Ready) (code : r.motion.sample.Code C Y) : Nonempty (r.Player C Y) := by
  have slots := fun i => (jets (h.full i) (h.phase i)).slots
  cases isEmpty_or_nonempty ι
  · exact ⟨⟨h, slots, code, fun _ => Y, fun i => isEmptyElim i, fun _ => rfl,
      fun _ => code.rational, fun i => isEmptyElim i⟩⟩
  rename_i ne
  obtain ⟨i⟩ := ne
  have g := (h.phase i).jetSetup.good
  have d := g.sectionLaws.d_act code.core
  simp only [← code.rational.coe_rd, ← EReal.coe_mul] at d
  refine ⟨⟨h, slots, code, (fun z => r.motion.sample.act C z Y), (fun _ _ => rfl),
    g.sample.action.rk_act code.core, ?_, ?_⟩⟩
  · intro z
    exact Bundle.d_ne_bot.mp (by rw [d]; exact EReal.coe_ne_bot _)
  · intro _ z
    rw [Bundle.rd,d,EReal.toReal_coe]

end Roster

theorem stable [SetupAPI] [KernelAPI] [TiltAPI] [HaveTapeDepth] (jets : PhaseTheorem)
    (gate : Gate) : StableTheorem := by
  intro R _ P L G _ _ _ _ _ _ _ _ ι _ r h B
  exact {
    radial := (h.sound B).iso
    mask := fun w _ e =>
      ⟨(h.mask_compl B w e).inf_eq_bot,(h.mask_compl B w e).sup_eq_top⟩
    inter := h.inter B
    rank := h.mask_rank B
    meterTop := fun w => h.metered (h.splits_top B w)
    metered := h.metered
    dial := h.dial_eq
    fees := fun hp le => h.fees hp le B
    stable := by
      intro U su w vu C Y code
      obtain ⟨p⟩ := Roster.player jets h code
      exact p.finish gate (su.splits w) (p.stable_rank su vu)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
