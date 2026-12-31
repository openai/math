module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Spring
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Lip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Scalar jet degree and metric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open Bundle

variable {B : Base} [B.R.NeutralTensor]
variable {L : ℝ} {t : Tape B.P L}
variable (r : Spring B t)

variable (Z : Gate L) {A : B.R.N} {X Y : NC A}

theorem Spring.dist_send (h : Member B.D A X) (k : Member B.D A Y) :
    dist (r.send Z X) (r.send Z Y) = dist X Y * (slot t Z).rank := by
  have a := r.core h
  have b := r.core k
  unfold Spring.send
  rw [dist_inf_eq, dist_inf_eq, ← (r.slots.natural ..).inf a b, r.slots.rank a,
    r.slots.rank b, r.slots.rank (r.action.core_inf a b)]
  unfold slot
  ring

theorem Spring.degree (h : Member B.D A X) (rx : (B.R.ofN A).Rational X) :
    ((B.R.ofN A).tensor (slot t Z)).d (r.send Z X) = (bill t Z X : EReal) := by
  have c : r.M.sample.Code _ X := ⟨r.core h, rx⟩
  have d := (r.slots.graded c Z.1 Z.2 (a := 0) bot_le le_rfl
    (by rw [r.slots.top]; exact rational_top _)
    (by rw [r.slots.bottom]; exact rational_bot _)).degree
  simp only [Jet.Slot.gr, Jet.Slot.den, grCut, r.slots.bottom, r.slots.top,
    AF.sub_top, AF.sub_bot] at d
  simp only [le_top, inf_of_le_left, bot_le, sup_of_le_left, tsub_zero] at d
  erw [rd_bot, sub_zero, rd_top, rd_bot, sub_zero] at d
  refine (r.slots.rational c Z.1 Z.2).coe_rd.symm.trans ?_
  rw [d, Box.moment_profile]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
