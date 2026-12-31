module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetGap
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull

/-! Aperture: to put a cylinder in a grade jet, it suffices to put its restriction
to the lower kernel inside the jet. Compare `Wisps`. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

private lemma cyl_pre {X A B : R.G} (f : Mor A B) (p : Sb X) :
    (X ◁ₐ f).pull ((tRight B).sub p) = (tRight A).sub p ⊔ (tLeft X).sub f.ker := by
  simpa [Sb.boxPlus] using (p.boxPlus_pull_right (R.exact_leftG _).leftExact f ⊥).symm

private lemma cyl_push {X A B : R.G} (f : Mor A B) (hf : f.Epic) (p : Sb X) :
    (X ◁ₐ f).push ((tRight A).sub p) = (tRight B).sub p := by
  conv_rhs => rw [← ((R.exact_leftG X).map_epic hf).push_pull ((tRight B).sub p)]
  change (X ◁ₐ f).push _ = (X ◁ₐ f).push ((X ◁ₐ f).pull _)
  rw [cyl_pre, (R.exact_leftG X).sub_ker]
  change _ = (X ◁ₐ f).push (_ ⊔ (X ◁ₐ f).ker)
  rw [← Mor.pull_push, Mor.push_pull, inf_of_le_left (Mor.push_le_range ..)]

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    {P₀ : Port L} {w : ℝ} {a b : Profile G} {C : R.Bundle} {Y : C.Cut}
    (h : l.HasSlots) (hp : l.PortJets s)
    (ok : l.slots.GOK w a b) (hb : P₀.Broad w b)

private lemma e_epic (h : l.HasSlots) (ok : l.SlotOK w b) (hb : P₀.Broad w b) :
    (l.portG P₀ w b).Epic := by
  exact Bundle.epic_map _ _ (h.portMap_epic _ ok hb)

private lemma e_ker (h : l.HasSlots) (ok : l.SlotOK w b) (hb : P₀.Broad w b)
    (hr : (P₀.S t w).Rational (P₀.F l w b)) :
    (l.portG P₀ w b).ker = P₀.F l w b := by
  unfold Tape.Label.portG
  rw [← Bundle.fiber_ker, h.portMap_ker _ ok hb, hr.fiber_sat]

include h hp ok hb

theorem grade_clear (hg : GenericLaws l s) (hr : (P₀.S t w).Rational (P₀.F l w b))
    (hc : C.Neutral) (hy : C.Clear Y) (core : s.Core C Y) :
    l.gradeJet s w a b C Y = (tRight (l.slots.grade w a b).gen).sub Y := by
  let Z := (tRight (l.slots.slot w b).gen).sub Y
  have eq : l.seedJet s w b C Y = Z := by
    apply (R.exact_leftG C.gen |>.map_epic (e_epic h ok.right hb)).pull_injective
    change (C.gen ◁ₐ _).pull _ = (C.gen ◁ₐ _).pull _
    unfold Z
    rw [seed_pull hg h hp ok.right hb hr core, hg.clear hb.fits hc hy, cyl_pre, e_ker h ok.right hb hr]
  rw [Tape.Label.gradeJet, eq, cyl_pre]
  rw [((Bundle.monic_map_iff _ _ _).mpr (h.valid.inc_short ok).monic).ker]
  simp

theorem grade_cylinder (hr : (P₀.S t w).Rational (P₀.F l w a)) (hy : s.Core C Y)
    (X : C.Cut)
    (rect : (tRight (P₀.S t w).gen).sub X ⊓ P₀.D l w a C ≤ jet l s P₀ w b C Y) :
    (tRight (l.slots.grade w a b).gen).sub X ≤ l.gradeJet s w a b C Y := by
  rw [Tape.Label.gradeJet, ← Mor.push_le_iff, hp _ ok.right hb _ hy]
  refine le_trans ?_ ((C.gen ◁ₐ l.portG P₀ w b).push_mono rect)
  let i := (l.slots.grade w a b).map _ (l.slots.inc w a b)
  let p := (l.slots.slot w b).map _ (l.slots.res w b a)
  let e := l.portG P₀ w b
  have ip : (C.gen ◁ₐ i) ≫ₐ (C.gen ◁ₐ p) = 0 := by
    rw [← wl_seq]
    unfold i p
    rw [Bundle.map_seq_map, (h.valid.inc_short ok).exact.seq_eq_zero]
    change (tLeft C.gen).map _ = _
    simp
  have ep : e ≫ₐ p = l.portG P₀ w a := by
    unfold e p Tape.Label.portG
    rw [Bundle.map_seq_map, h.portMap_res _ ok hb]
  have D : P₀.D l w a C = (C.gen ◁ₐ e).pull (C.gen ◁ₐ p).ker := by
    rw [← Mor.ker_seq, ← wl_seq, ep]
    exact (congrArg (tLeft C.gen).sub (e_ker h ok.left (hb.mono ok.le) hr).symm).trans
      ((R.exact_leftG _).sub_ker _)
  rw [D, Mor.push_inf_pull, cyl_push _ (e_epic h ok.right hb)]
  rw [Mor.push_le_iff, Mor.pull_inf, cyl_pre, ← Mor.ker_seq, ip]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
