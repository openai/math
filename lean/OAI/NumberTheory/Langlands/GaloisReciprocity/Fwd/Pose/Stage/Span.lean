module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Reading
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Strong

/-! Screen cylinders and reading trajectories. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

variable [WindowUp] [Weave]
namespace Page

variable {d} (J : d.Page) (A B : d.R.Bundle)

def left (X : J.Panel A) : J.Panel (A.tensor B) :=
  fun t => (J.site t).left A B (X t)

def right (Y : J.Panel B) : J.Panel (A.tensor B) :=
  fun t => (J.site t).right A B (Y t)


section
omit [Weave]

theorem rk_left (X) : rk (J.hit (J.left A B X)) = B.rank * rk (J.hit X) := by
  apply (mass_hit _).unique
  apply ((mass_hit X).const_mul _).congr
  exact .of_forall fun t => by rw [left,RankHom.rk_apply,Site.left_scale]

theorem gap_left (X Y) :
    gap (J.hit (J.left A B X)) (J.hit (J.left A B Y)) =
      B.rank * gap (J.hit X) (J.hit Y) := by
  apply (mass_hit_gap ..).unique
  apply ((mass_hit_gap X Y).const_mul _).congr
  exact .of_forall fun t => by rw [left,left,RankHom.gap_apply,Site.left_scale]

theorem mono_left {X Y} (h : J.hit X ≤ J.hit Y) :
    J.hit (J.left A B X) ≤ J.hit (J.left A B Y) :=
  gap_eq_zero.mp (by rw [gap_left,gap_eq_zero.mpr h,mul_zero])

theorem show_up (x : Row → A.Cut) :
    J.showPanel _ (fun t => up A B (x t)) = J.left A B (J.showPanel _ x) :=
  funext fun t => (J.site t).sp_up A B (x t)

theorem print_up {x y} (h : J.print A x ≤ J.print A y) :
    J.print _ (fun t => up A B (x t)) ≤ J.print _ (fun t => up A B (y t)) := by
  rw [print,print,show_up,show_up]
  exact J.mono_left _ _ h

end

section
omit [WindowUp]

theorem rk_right (X) : rk (J.hit (J.right A B X)) = A.rank * rk (J.hit X) := by
  apply (mass_hit _).unique
  apply ((mass_hit X).const_mul _).congr
  exact .of_forall fun t => by rw [right,RankHom.rk_apply,Site.right_scale]

theorem gap_right (X Y) :
    gap (J.hit (J.right A B X)) (J.hit (J.right A B Y)) =
      A.rank * gap (J.hit X) (J.hit Y) := by
  apply (mass_hit_gap ..).unique
  apply ((mass_hit_gap X Y).const_mul _).congr
  exact .of_forall fun t => by rw [right,right,RankHom.gap_apply,Site.right_scale]

theorem mono_right {X Y} (h : J.hit X ≤ J.hit Y) :
    J.hit (J.right A B X) ≤ J.hit (J.right A B Y) :=
  gap_eq_zero.mp (by rw [gap_right,gap_eq_zero.mpr h,mul_zero])

theorem show_back (x : Row → B.Cut) :
    J.showPanel _ (fun t => back A B (x t)) = J.right A B (J.showPanel _ x) :=
  funext fun t => (J.site t).sp_back A B (x t)

theorem print_back {x y} (h : J.print B x ≤ J.print B y) :
    J.print _ (fun t => back A B (x t)) ≤ J.print _ (fun t => back A B (y t)) := by
  rw [print,print,show_back,show_back]
  exact J.mono_right _ _ h

end

end Page

variable [d.Stable]

namespace Strong

variable {d} {A B : d.R.Bundle} {x : ℝ → A.Cut} {y : ℝ → B.Cut}

omit [Weave] in
theorem left (hx : d.Strong A x) (hb : B.Neutral) :
    d.Strong (A.tensor B) (fun t => up A B (x t)) where
  toHorizontal := hx.tRight hb
  thin C := le_antisymm ((d.thin C).print_up A B (hx.thin C).le)
    ((d.thin C).print_up A B (hx.thin C).ge)

omit [WindowUp] in
theorem right (hy : d.Strong B y) (ha : A.Neutral) :
    d.Strong (A.tensor B) (fun t => back A B (y t)) where
  toHorizontal := hy.tLeft ha
  thin C := le_antisymm ((d.thin C).print_back A B (hy.thin C).le)
    ((d.thin C).print_back A B (hy.thin C).ge)

theorem tensor (hx : d.Strong A x) (hy : d.Strong B y) :
    d.Strong (A.tensor B) (fun t => (x t).tensor (y t)) := by
  simp only [d.tensor_rect]
  exact (hx.left hy.neutral).inf (hy.right hx.neutral)

end Strong

variable {B C : Box d.L} {n : ℕ}

theorem strong_box (hb : B.mass ≤ d.width n) (hc : C.mass ≤ d.width d.w) :
    d.Strong (d.duet n) (fun t => d.box n (B.shift t) (C.shift t)) :=
  (d.strong_slot hb).tensor (d.strong_slot hc)

theorem strong_pred (w : d.w ≤ n) (h : d.g.Near B C)
    {c} (hc : (d.duet n).Clear c) :
    d.Strong (d.duet d.w) (fun t => d.pred w c (B.shift t) (C.shift t)) :=
  ((d.strong_box ((d.fit h).le.trans (d.wider w)) (d.fit h.symm).le).inf
    (strong_clear (d.duet_neutral n) hc)).push (d.duet_neutral _) (d.down_integral w)

theorem strong_reading [d.Visible] (m) (h : d.g.Near B C)
    {F} (hf : MeasurableSet F) :
    d.Strong (d.duet d.w) (fun t => (d.reading m (B.shift t) (C.shift t)).cell F) := by
  refine Strong.of_approx fun ε he => ?_
  obtain ⟨_,w,_,hc,a⟩ := d.reading_approx m hf he
  exact ⟨_, d.strong_pred w h hc, fun t => a _ _ (h.shift _)⟩

attribute [local instance] RankMetric.topologicalLattice

omit [WindowUp] [Weave] in
theorem continuous_pred (w : d.w ≤ n) (c) (hb : B.mass ≤ d.width n)
    (hc : C.mass ≤ d.width d.w) :
    Continuous fun t : ℝ × ℝ => d.pred w c (B.shift t.1) (C.shift t.2) := by
  simp only [pred, box, d.tensor_rect]
  have l := ((d.horizontal_slot hb).tRight (d.neutral d.w)).continuous
  have r := ((d.horizontal_slot hc).tLeft (d.neutral n)).continuous
  exact (d.down w).continuous_push.comp
    (((l.comp continuous_fst).inf (r.comp continuous_snd)).inf continuous_const)


theorem continuousOn_reading [d.Visible] (m)
    {F} (hf : MeasurableSet F) :
    ContinuousOn (fun t : ℝ × ℝ => (d.reading m (B.shift t.1) (C.shift t.2)).cell F)
      {t | d.g.Near (B.shift t.1) (C.shift t.2)} := by
  intro t ht
  change d.g.Near (B.shift t.1) (C.shift t.2) at ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨_,w,c,_,a⟩ := d.reading_approx m hf (show 0 < ε/3 by positivity)
  have ct := d.continuous_pred w c (B := B) (C := C)
    (by simpa only [mass_shift] using (d.fit ht).le.trans (d.wider w))
    (by simpa only [mass_shift] using (d.fit ht.symm).le)
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (ct.continuousAt (x := t)).continuousWithinAt (ε/3) (by positivity)]
    with s hs k
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (a _ _ hs) k)
      ((dist_comm ..).trans_le (a _ _ ht))).trans_eq (by ring))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
