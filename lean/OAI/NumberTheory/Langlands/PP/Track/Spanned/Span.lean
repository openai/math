module

public import OAI.NumberTheory.Langlands.PP.Track
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.PP.Identification
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Chart for a PP track via a span

A span of additive functors F ← H → G, identifying G with an interval
of F, gives an identification of PP systems.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PP.Track

open scoped Ac

universe u

variable {C D : Ac.{u}} [Abel D] {F H G : AF C D}

/-- A span expressing a track as a PP system. -/
structure Spanned (t : F.pp.Track) (i : AT H F) (p : AT H G) : Prop where
  monic (X) : (i.app X).Monic
  epic (X) : (p.app X).Epic
  range (X) : (i.app X).range = t.hi X
  kernel (X) : (i.app X).push (p.app X).ker = t.lo X

namespace Spanned

variable {t : F.pp.Track} {i : AT H F} {p : AT H G} (h : t.Spanned i p)
variable {X Y : C}
include h

/-- Lattice isomorphism in one sort. -/
def chart (h : t.Spanned i p) (X : C) : Sb (G X) ≃o t.pp.pred X where
  toFun x :=
    ⟨(i.app X).push ((p.app X).pull x),
     (h.kernel X).symm.trans_le ((i.app X).push_mono ((p.app X).ker_le_pull _)),
     ((i.app X).push_le_range _).trans_eq (h.range X)⟩
  invFun y := (p.app X).push ((i.app X).pull y.val)
  left_inv x := by
    dsimp
    rw [(h.monic X).pull_push, (h.epic X).push_pull]
  right_inv y := by
    apply ext
    dsimp
    rw [Mor.pull_push, Mor.push_sup, Mor.push_pull, h.kernel, h.range,
        inf_eq_left.mpr y.upper, sup_eq_left.mpr y.lower]
  map_rel_iff' := by
    intro a b
    exact (h.monic X).push_le_push.trans (h.epic X).pull_le_pull

theorem chart_val (x : Sb (G X)) :
    (h.chart X x).val = (i.app X).push ((p.app X).pull x) := rfl

theorem chart_symm (y : t.pp.pred X) :
    (h.chart X).symm y = (p.app X).push ((i.app X).pull y.val) := rfl

theorem inc (f : Mor X Y) (a : Sb (G X)) (b : Sb (G Y)) :
    t.pp.map f (h.chart X a) ≤ h.chart Y b ↔
      (G.map f).push a ≤ b := by
  rw [← val_le, val_map, sup_le_iff, and_iff_left (h.chart Y b).lower,
    h.chart_val, h.chart_val]
  change (F.map f).push ((i.app X).push ((p.app X).pull a)) ≤
    (i.app Y).push ((p.app Y).pull b) ↔ _
  rw [← Mor.seq_push, ← i.natural, Mor.seq_push, (h.monic Y).push_le_push]
  rw [Mor.push_le_iff, Mor.push_le_iff, ← Mor.seq_pull, p.natural, Mor.seq_pull,
    (h.epic X).pull_le_pull]

/-- Identification of positive primitive systems. -/
def identification (h : t.Spanned i p) : G.pp.Identification t.pp where
  iso := h.chart
  inc := h.inc

theorem grade_eq_chart (x : F.pp.pred X) :
    t.grade x = h.chart X ((p.app X).push ((i.app X).pull x)) := by
  apply ext
  rw [val_grade, h.chart_val, Mor.pull_push, Mor.push_sup, Mor.push_pull,
      h.range, h.kernel]

theorem chart_symm_grade (x : F.pp.pred X) :
    (h.chart X).symm (t.grade x) = (p.app X).push ((i.app X).pull x) := by
  rw [h.grade_eq_chart, OrderIso.symm_apply_apply]

end Spanned
end OAI.NumberTheory.Langlands.PP.Track
