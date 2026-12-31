module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetCompare
public import OAI.NumberTheory.Langlands.FundamentalCurve.ExactTriangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.AF.Covers

/-!
# Exact grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac


section

variable {R S : Arith} {C : Ac} {F : AF C R.B} {G H : AF C S.B}
    (m : BasedAddMap F G) (n : BasedAddMap F H) {X : C} (U : Sb (F.bundle X).obj)

theorem cut_fiber_rat : (G.bundle X).Rational (m.cut ((F.bundle X).fiber U)) := by
  unfold BasedAddMap.cut
  rw [m.giso_hom, ← m.fiber_sub]
  exact (Bundle.rational_fiber ..).push _ _

theorem cut_fiber_sat (hu : IsBundle U.quot) :
    (m.ciso X).hom.pull ((G.bundle X).sat (m.cut ((F.bundle X).fiber U))) = m.c.sub U := by
  rw [← (cut_fiber_rat m U).sat_pull (m.bundle (F.bundle X)), ← m.giso_hom,
    BasedAddMap.cut, (m.giso X).hom_monic.pull_push,
    ← m.fiber_sub, m.exactC.sub_eq_ker_proj, Bundle.fiber_ker _ (m.bundle (Bundle.of U.quot)),
    Bundle.sat_ker]


theorem pull_fiber (hu : IsBundle U.quot)
    (f : Mor (m.c (F.bundle X).obj) (n.c (F.bundle X).obj))
    (g : Mor (G.bundle X).obj (H.bundle X).obj)
    (fit : f ≫ₐ (n.ciso X).hom = (m.ciso X).hom ≫ₐ g)
    (p : ∀ q : (F.bundle X).Cut, ((G.bundle X).map _ g).pull (n.cut q) = m.cut q) :
    f.pull (n.c.sub U) = m.c.sub U := by
  rw [← cut_fiber_sat n U hu, ← Mor.seq_pull, fit, Mor.seq_pull,
    ← (cut_fiber_rat n U).sat_pull (G.bundle X), p, cut_fiber_sat m U hu]

end

namespace HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}
variable {s : Sample P G} {w : ℝ} {a b : Profile G}

private theorem HasJet.rkInner (j : S.HasJet T l s w a b) (X) :
    T.H.rk ((S.jet T l s w a b).c X) = t.mult * (b.mass - a.mass) * S.H.rk X :=
  (T.H.rank_iso ((S.jet T l s w a b).fiber.app X)).trans (j.valid.rank _)

theorem JetLaws.to_exact [IntervalAPI] (j : S.JetLaws T l s)
    (h : SlotEstimates l s) (hs : S.F.FormGenerates false) :
    S.ExactJetLaws T l s := by
  refine ⟨j, ?_⟩
  intro w a b c ok ok'
  have co := ok.trans ok'
  have tv := j.slots.valid.toValid
  have j₁ := j.hasJet ok'
  have j₂ := j.hasJet co
  have j₃ := j.hasJet ok
  have u := j.res ok' co ok.le le_rfl
  have v := j.res co ok le_rfl ok'.le

  refine extend_short j₁.based.exactC j₂.based.exactC j₃.based.exactC hs ?_ ?_ ?_ ?_
  · intro X
    erw [j₂.rkInner, j₁.rkInner, j₃.rkInner]
    ring
  · intro X
    erw [j₂.valid.affine X, j₁.valid.affine X, j₃.valid.affine X,
      tv.deg_grade co, tv.deg_grade ok', tv.deg_grade ok]
    ring
  · intro X
    exact AF.Covers.short (F := AF.id T.H.C)
      ⟨j₁.baseIso X,j₂.baseIso X,u X⟩ ⟨j₂.baseIso X,j₃.baseIso X,v X⟩
      (fun _ _ _ _ => id)
      (T.H.exact_left (T.F.bundle X).obj (tv.triangle ok ok'))
  · intro X U hu
    apply pull_fiber j₁.based j₂.based U hu _
      ((T.F.bundle X).obj ◁ₐ (T.slots l).gres w b c a c) (u X)
    intro q
    have eq := j₁.cut_same j₂ h j.slots ok' co ok.le q
    rw [← fiberLeft] at eq
    exact eq

end HStage
end OAI.NumberTheory.Langlands.FundamentalCurve
