module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fluid
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.Profile.Splits
import OAI.NumberTheory.Langlands.Profile.Splits.MassSplit
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-! The critical-width evaluation is fluid (so strict isomorphism). -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G} {S : HStage R W}

variable (S) in
theorem rank_wire (X : W.N) : (S.F.bundle X).rank = (W.ofN X).rank := by
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
  exact ((S.realize.rank_eq _).symm.trans
    (R.rank_iso (S.realize.fiber.app (S.F.bundle X).obj)).symm).trans
      (R.rk_iso (S.realize.ciso X))

theorem HasSlots.critical (h : S.HasSlots l) (ha : l.HasSlots) (ht : t.Valid)
    (hall : S.AllSlots l) {f : Profile G}
    (hf : l.SlotOK f.mass f) (pos : 0 < f.mass)
    (split : Profile.Splits (l.SlotOK f.mass))
    (n : W.OK (t.T f.mass)) :
    (S.F.bundle n.inN).Fluid ((S.slots l).slot f.mass f) (S.eval l f.mass f n) := by
  have ok := hall.ok hf
  apply Bundle.fluid_of_quotients
  · rw [h.valid.rank ok, slots_mult, rank_wire]
    exact ht.rank pos.le
  intro k hk
  rw [h.valid.rank ok, slots_mult, ← div_lt_iff₀' ht.mult_pos] at hk
  obtain ⟨g,hg,-,le,lo,hi⟩ := split.mass_between (ha.valid.zero _) hf bot_le
    (by rw [Profile.mass_zero]; exact pos) hk hk
  have ok' := hall.ok hg
  refine ⟨_,(S.slots l).res _ f g,?_,?_⟩
  · rw [h.eval_res ha ⟨ok',ok,le⟩ pos.le]
    exact h.eval_epic ha ok' hi _
  · rw [h.valid.rank ok', slots_mult]
    exact (div_lt_iff₀' ht.mult_pos).mp lo
