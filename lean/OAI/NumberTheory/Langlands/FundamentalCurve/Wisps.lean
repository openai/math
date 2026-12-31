module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
import OAI.NumberTheory.Langlands.FundamentalCurve.DescendGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.GradeEstimates
import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Skein
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotEstimates
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Exact comparison of layer gap with grade gap
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}

variable {w : ℝ} {a b : Profile G} {C : R.Bundle} {Y : C.Cut}

private theorem cyl_pre {X A B : R.G} (f : Mor A B) (p : Sb X) :
    (X ◁ₐ f).pull ((tRight B).sub p) = p.boxPlus f.ker := by
  simpa [Sb.boxPlus] using (p.boxPlus_pull_right (R.exact_leftG _).leftExact f ⊥).symm

theorem SlotEstimates.layerGap (h : SlotEstimates l s)
    (ok : l.slots.GOK w a b) (bw : b.mass < w) (hy : s.Core C Y) (X : C.Cut) :
    gap (l.gradeJet s w a b C Y) ((tRight (l.slots.grade w a b).gen).sub X) =
    gap (layer l s .tape w a b C Y) (skeinStripe l w b X) := by
  let i := (l.slots.grade w a b).map _ (l.slots.inc w a b)
  let p := (l.slots.slot w b).map _ (l.slots.res w b a)
  let e := l.portG .tape w b
  have h₀ := h.valid.inc_short ok
  have hi : i.Monic := (Bundle.monic_map_iff _ _ _).2 h₀.monic
  have eq : i.range = p.ker := by
    unfold i p
    rw [← Bundle.fiber_range, ← Bundle.fiber_ker, h₀.exact.range]
  have r : (C.gen ◁ₐ i).range = (C.gen ◁ₐ p).ker := by
    refine ((R.exact_leftG C.gen).sub_range i).symm.trans ?_
    rw [eq]
    exact (R.exact_leftG C.gen).sub_ker p
  have hp : (Port.tape (L := L)).Broad w b := bw
  have ep : e ≫ₐ p = l.portG .tape w a := by
    unfold e p Tape.Label.portG
    rw [Bundle.map_seq_map, h.ambient.portMap_res _ ok hp]
  let Z := (tRight (l.slots.slot w b).gen).sub X
  have z : (C.gen ◁ₐ i).pull Z = (tRight (l.slots.grade w a b).gen).sub X := by
    unfold Z
    rw [cyl_pre, hi.ker]
    simp [Sb.boxPlus]
  have z' : (C.gen ◁ₐ e).pull Z = skeinStripe l w b X := by
    unfold Z e
    rw [cyl_pre, h.port_ker ok.right hp]
    rfl
  rw [← z, ← Mor.gap_gc, Tape.Label.gradeJet, Mor.push_pull, r,
    ← (h.epic ok.right hp C).push_pull (_ ⊓ _), Mor.gap_gc, z',
    Mor.pull_inf, h.port_pull ok.right hp hy, ← Mor.ker_seq, ← wl_seq, ep,
    h.kernel ok.left (hp.mono ok.le)]
  rfl

theorem SlotEstimates.dist_grade (h : SlotEstimates l s)
    (ok : l.slots.GOK w a b) (bw : b.mass < w) (hy : s.Core C Y)
    {X : C.Cut} (hr : rk X = rk Y) :
    dist (l.gradeJet s w a b C Y) ((tRight (l.slots.grade w a b).gen).sub X) =
      2 * gap (layer l s .tape w a b C Y) (skeinStripe l w b X) := by
  rw [← h.layerGap ok bw hy, two_mul]
  refine add_left_cancel_iff.mpr ?_
  change gap ((Sb.pair _ _).left X) _ = gap _ ((Sb.pair _ _).left X)
  simp only [gap, h.grade_rank ok hy, IndepPair.rk_left, Sb.rk_top, hr]
  have r : len R.G (l.slots.grade w a b).gen = t.mult * (b.mass - a.mass) := by
    change (l.slots.grade w a b).rank = _
    simpa only [l.slots_mult] using h.valid.rank_grade ok
  rw [r, mul_comm, inf_comm]

variable [Ambient R] {W : WireClass R} {S : HStage R W} {X : W.N}

theorem SlotEstimates.dist_jetCut (h : SlotEstimates l s) (hs : S.HasSlots l)
    {p : (S.F.bundle X).Cut} (hy : s.Core _ (S.realize.cut p))
    {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ k : ℝ, 0 < k ∧
      ∀ {w} {a b : Profile G}, (S.slots l).GOK w a b → S.HasJet S l s w a b → b.mass < w →
        ∀ q, rk (S.realize.cut q) = rk (S.realize.cut p) →
        ∀ {Z : Set (TimeGroup G)}, Z.Finite →
          (∀ z ∈ Z, s.act _ z (S.realize.cut p) = S.realize.cut q) →
          Skein (b - a) U k Z →
            dist (S.jetCut S l s w a b p) ((tRight ((S.slots l).grade w a b).gen).sub q) ≤
            t.mult * (b.mass - a.mass) * ε := by
  obtain ⟨U,hu,k,hk,H⟩ := h.skein h.setup.toSetup hy (half_pos he)
  refine ⟨U,hu,k,hk,?_⟩
  intro w a b ok j bw q r Z f hz sk
  erw [← (hs.isometry_realizeGradeCut ok).dist_eq, j.realize_cut,
    ← hs.plate_cut ok, TMap.Plate.rcyl, BasedTMap.frame_cut,
    h.dist_grade (S.gok_ambient _ ok) bw hy r, ← Profile.mass_sub_of_le ok.le]
  linarith only [H ok.le bw.le _ _ f hz sk]

end OAI.NumberTheory.Langlands.FundamentalCurve
