module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Card
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.FactorDeck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Slots in scope and the inclusion to the full stage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

include h

theorem card {T : HStage R W} (g : Lantern l s T)
    {K : Subgroup (TimeGroup G)}
    (scope : ∀ b, (∀ z ∈ K, b.right z = b) → T.SlotScope l b) :
    Card T l s K := by
  have ok {w b} (hb : l.Regular b) (i : ∀ z ∈ K, b.right z = b) (m : b.mass < w) :
      (T.slots l).OK w b :=
    ⟨⟨h.firm _ hb, .inl m⟩, scope _ i⟩
  refine ⟨g.horizon, ok, g.slots.valid, ?_, g.valid.rank_grade, ?_,
    fun _ => g.valid.inc_zero_isIso .., ?_⟩
  · intro w b o m n
    have a := g.est.ambient
    have : BasedFibers := ⟨fun m => m.fiber_sub, fun m => m.sub_sat⟩
    exact ⟨g.slots.eval_epic a o m n, _, HStage.evalFiber_rat .., (HStage.sat_evalFiber ..).symm,
      g.slots.realize_evalFiber a g.est.packet o (b.mass_nonneg.trans m.le) n⟩
  · intro w a b o
    have q := g.slots.covers_inc o
    exact ⟨q.src,q.eq⟩
  · intro w a b S
    exact ⟨ok S.lo S.lo_inv ((Profile.mass_le_mass S.le).trans_lt S.broad),
      ok S.hi S.hi_inv S.broad,S.le⟩

theorem matched [BasedUniqueAPI] [BasedLiftAPI false]
    {U : R.wires.Sub} (g : Camp W U l s) (le : U ≤ s.D.sub) :
    Match (W.deck s.D.sub) (W.deck U) l s := by
  let T := W.deck U
  let S := W.deck s.D.sub
  have tape := g.lamp.widths
  have f := h.base tape
  have th := h.theory tape
  have vt := g.lamp.horizon
  have vs := f.lamp.horizon
  constructor
  · obtain ⟨i,o,_⟩ := lift_triangle vt.generates T.realize S.realize
      vt.cutExact vs.cutExact (by
        intro X p
        exact ⟨_,f.toBody.show_own (le (g.toBody.has p))⟩)
    exact ⟨i,o⟩
  · intro i o
    exact (BasedTMap.nonempty_iso_iff _ _ vt.generates (by simp) (by simp)).mpr
      (by intro X p; exact (i.seq_cut S.realize.toBasedAddMap p).trans (o p))
  · intro i o w a b ok
    have ok' := h.grade tape (T.gok_ambient l ok)
    have moves := th.over g.lamp.slots f.lamp.slots o
    refine ⟨ok', th.pre vt vs vt.toValid le_rfl le_rfl (m := i) o ok,
      th.post vs vt.toValid vs.toValid le_rfl le_rfl i.rank_eq
        ⟨1, ?_⟩ ok ok' (moves _) (moves _)⟩
    intro X
    rw [one_mul, zero_mul, add_zero]
    exact i.deg_eq X

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
