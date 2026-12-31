module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Theorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Gate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Settle
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Meter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Conclusion of the degree argument once the rank is exact
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "J" => r.arrayJet B w C Y

omit [Fintype ι] in
private lemma slot_rd (i) (B : Box L) (w : ℝ) :
    (C.tensor ((r.tape i).S B w)).rd (slotJet (r.label i) r.motion.sample B w C Y) =
      rk Y * ((r.tape i).S B w).deg + (r.tape i).mult * B.moment * C.rd Y := by
  have k := h.slots i
  have j := (k.graded h.code B w (a := 0) bot_le le_rfl
    (k.top .. ▸ Bundle.rational_top _) (k.bottom .. ▸ Bundle.rational_bot _)).degree
  simp only [Slot.gr, Slot.den, k.top, k.bottom, AF.sub_top, AF.sub_bot, grCut, inf_top_eq,
    sup_bot_eq, Bundle.rd_bot, Bundle.rd_top, sub_zero, tsub_zero, Box.moment_profile] at j
  rw [Bundle.rd_bot, sub_zero] at j
  exact j

variable [Ambient R]

private lemma jet_rd :
    (T).rd J = rk Y * (S₀).deg + r.M B w ⊤ * C.rd Y := by
  rw [jet_eq, Mixer.degree _ (fun i => (h.slots i).rational h.code B _), h.ready.top_M,
    (r.mixer B w).degree_total, Roster.weight, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h.slots i).rank h.code.core, h.slot_rd]
  unfold slot
  ring

private lemma even : h.burden (⊥ : (S₀).Cut) ⊤ = 0 := by
  simp only [burden, grCut, AF.sub_bot, AF.sub_top, inf_top_eq, sup_bot_eq, h.jet_rd,
    Bundle.rd_bot, Bundle.rd_top, h.ready.bot_M]
  rw [Bundle.rd_bot]
  ring

variable [TiltAPI] {a : (r.S B w).Cut}

private lemma plates (x : h.Plate a) :
    (T).d (J ⊓ col a) =
      (rk Y : EReal) * (S₀).d a + C.d Y * (r.M B w a : EReal) ∧
    r.Projection B w C Y a := by
  have lo := h.bot B w
  have hi := h.top B w
  obtain ⟨s,t⟩ := burden_split lo x hi bot_le le_top
  rw [h.even] at s t
  have l := settle lo x bot_le
  have u := settle x hi le_top
  have l' : h.burden ⊥ a = 0 := by linarith only [s,l,u]
  have u' : h.burden a ⊤ = 0 := by linarith only [s,l,u]
  constructor
  · rw [← ((h.jet_rational B w).inf x.den).coe_rd, ← x.rational.coe_rd,
      ← h.code.rational.coe_rd, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    rw [burden, AF.sub_bot, grCut_lo_bot, Bundle.rd_bot, Bundle.rd_bot, h.ready.bot_M] at l'
    linarith only [l']
  · refine ⟨x.den, (h.jet_rational B w).sup x.den, ?_, ?_, ?_⟩
    · have d := (cap x hi le_top).2
      rw [AF.sub_top, grCut_hi_top, Sb.rk_top] at d
      exact d
    · rw [burden, AF.sub_top, grCut_hi_top, Bundle.rd_top] at u'
      linarith only [u']
    · rw [AF.sub_bot, AF.sub_top, grCut_hi_top, sup_bot_eq, grCut_hi_top] at t
      exact (t (add_nonpos l u)).symm

lemma finish (gate : Gate) (split : r.Splits B w a) (rx : rk (J ⊓ col a) = rk Y * rk a) :
    r.StableResult B w C Y a := by
  refine ⟨h.jet_rational B w, rx, ?_, fun q => (h.plates ⟨q,split,rx⟩).2⟩
  by_cases q : (S₀).Rational a
  · exact (h.plates ⟨q,split,rx⟩).1
  rcases (rk_nonneg Y).eq_or_lt with zero | pos
  · rw [← zero, zero_mul] at rx
    have eq : J ⊓ col a = ⊥ :=
      (eq_of_le_of_rk_ge bot_le (by rw [rx,Sb.rk_bot])).symm
    have deg : C.d Y = 0 := by
      have e : ⊥ = Y := eq_of_le_of_rk_ge bot_le (by rw [← zero,Sb.rk_bot])
      rw [← e, Bundle.d_bot]
    rw [eq, Bundle.d_bot, ← zero, EReal.coe_zero, zero_mul, deg, zero_mul, add_zero]
  · have d : (S₀).d a = ⊥ := not_ne_iff.mp (fun k => q (Bundle.d_ne_bot.mp k))
    have dl := gate C (S₀) _ _ a h.code.core.neutral pos
      (fun b => (rk_mono (inf_le_inf inf_le_left le_rfl)).trans (h.balance b))
      inf_le_right rx d
    rw [dl, d, EReal.mul_bot_of_pos (EReal.coe_pos.mpr pos), EReal.bot_add]

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
