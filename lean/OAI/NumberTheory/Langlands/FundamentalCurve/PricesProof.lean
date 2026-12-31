module

public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight
import Mathlib.Tactic.Linarith

/-!
# Computing slot prices
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}

private theorem ambient [Arith.HaveTiltTrick] [R.Full] (h : t.Valid) :
    R.Ambient := by
  have hi := infinite_of_isSparse_compl h.sparse
  let e := hi.natEmbedding
  exact Arith.HaveTiltTrick.ambient (fun n => P.place (e n)) fun i j hij =>
    h.places.coprime (e i).property (e j).property (Subtype.val_injective.ne (e.injective.ne hij))

section

variable [R.Ambient]

variable [HaveTapeTransfer]
variable (h : l.UnitPhase m)
include h

private theorem kdegree {f} (hf : l.Regular f) {w} (hw : f.mass < w) :
    -(t.T w).d (l.kernel w f) =
      (((l.energy f.signal).toReal + (w - f.mass) * f.moment : ℝ) : EReal) := by
  have w0 := f.mass_nonneg.trans hw.le
  have E := h.toPhase.affine f w hw
  rw [KernelSource.height_of_nonneg _ w0] at E
  change (t.T w).height (l.kernel w f) / ENNReal.ofReal t.mult = _ at E
  rw [h.mult, ENNReal.ofReal_one, div_one] at E
  rw [← (h.tape.neutral w0).coe_height, E, energyHeight, add_comm,
    EReal.coe_ennreal_add]
  have h1 := (h.toPhase.energy_ne_top f).mpr hf
  have h2 := mul_nonneg (sub_nonneg.mpr hw.le) f.moment_nonneg
  rw [EReal.coe_add, EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_ofReal, max_eq_left h2]

variable [Jet.SetupAPI]

private theorem degree (s : l.HasSlots) {f} (hf : l.Eligible f) {w} (hw : f.mass < w) :
    (l.slots.slot w f).deg =
      (l.energy f.signal).toReal + (w - f.mass) * f.moment := by
  have w0 := f.mass_nonneg.trans hw.le
  have ok : l.SlotOK w f := ⟨h.toPhase.firm hf.regular,.inl hw⟩
  have d := kdegree h hf.regular hw
  have r : (t.T w).Rational (l.kernel w f) := by
    apply Arith.Bundle.d_ne_bot.mp
    rw [← neg_neg ((t.T w).d _), d]
    simp only [Ne, EReal.neg_eq_bot_iff]
    exact EReal.coe_ne_top _
  have ses := R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, s.valid.eval_epic ok hw⟩
  rw [r.d_eq, ← s.valid.eval_ker ok w0, ← EReal.coe_neg] at d
  change (t.T w).deg = R.deg _ + (l.slots.slot w f).deg at ses
  rw [(h.tape.neutral w0).deg] at ses
  exact ((neg_eq_iff_add_eq_zero).mpr ses.symm).symm.trans (EReal.coe_eq_coe_iff.mp d)

private theorem cost (s : l.HasSlots) {f} (hf : l.Eligible f) :
    l.slotCost f = (l.energy f.signal).toReal := by
  rw [Tape.Label.slotCost, degree h s hf (lt_add_one _), h.mult, div_one]
  ring

variable [SlotsAPI]

private theorem pricesCore : l.Prices m :=
  let s := (h.toPhase.slotSetup h.full).slots.ambient
  { ambient := inferInstance
    spectral := h.toPhase.spectral_energy
    energy_ne_top := h.toPhase.energy_ne_top
    slots := s
    firm := h.toPhase.firm
    cost := cost h s
    deg := fun {w f} ok => by
      obtain ⟨v, hv⟩ := exists_gt (max w f.mass)
      have e := s.valid.deg ok ((le_max_left _ _).trans hv.le)
      rw [degree h s ok.eligible ((le_max_right _ _).trans_lt hv),
          Tape.Label.slots_mult, h.mult] at e
      rw [cost h s ok.eligible]
      linarith only [e]
    kernel := fun hf hw => by rw [cost h s hf]; exact kdegree h hf.regular hw }

end

public theorem SetupPricesAPI.of_slots
    [HaveTapeTransfer] [Arith.HaveTiltTrick] [Jet.SetupAPI] [SlotsAPI] : SetupPricesAPI where
  under h := pricesCore h
  prices h :=
    letI := ambient h.tape
    pricesCore h

end OAI.NumberTheory.Langlands.FundamentalCurve
