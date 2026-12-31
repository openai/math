module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ledger.Aft
public import OAI.NumberTheory.Langlands.ResonanceBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.CrossBill
import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-! # Agreement in quotient windows

Companion to ResonanceAPI, in the direction where one does **not**
start with actual arrows to other neutrals. Use any paired cuts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

/- Public copies of the private vistas in ARBill and ArithBill. -/
namespace OAI.NumberTheory.Langlands.AR
open ArithmeticIntersections
variable {I : Type} {n : I → ℝ} (R : AR n) (v : I) (X : R.C)

def prefixVista : Vista (Sb (R.gen X)) id where
  W t := Sb (R.win v X 0 t)
  sp t u := R.sp v u 0 t
  inc t H := ((R.win v X).ch 0 t 0 H).push
  back t H := ((R.win v X).ch 0 t 0 H).pull
  gc _ _ := Mor.gc _
  sp_mono _ := fun _ _ h => R.sp_mono v h _ _
  rk_sp ht u := by rw [R.rk_sp, sub_zero, max_eq_left ht]; rfl
  mass ht := by rw [Sb.rk_top, Sb.rk_top, R.len_win, sub_zero, max_eq_left ht]; rfl
  inc_inc _ h h' z := by
    rw [← Mor.seq_push, (R.win v X).ch_trans le_rfl h le_rfl h']
  rk_inc_inf ht h z u := by
    rw [← Mor.push_inf_pull, (R.sp_strict v u).pull ht h]
    exact (len _).sb_push_monic ((R.win_law v X).cut ht h).monic _

end OAI.NumberTheory.Langlands.AR

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
variable {R : Arith} [Coherent R] [Complete R]
    {v : R.Place} (s : Specialization v) [s.Good] (Y : R.Bundle)

def prefixVista : Vista Y.Cut (v.weight * ·) where
  W t := Sb (v.reduce 0 t Y.obj)
  sp t := s.sp 0 t Y
  inc t H := (v.slide 0 t 0 H Y.obj).push
  back t H := (v.slide 0 t 0 H Y.obj).pull
  gc _ _ := Mor.gc _
  sp_mono _ := s.sp_mono ..
  rk_sp ht u := by rw [s.rk_sp, width, sub_zero, max_eq_left ht]
  mass ht := by rw [← s.sp_top, s.rk_sp, width, sub_zero, max_eq_left ht]
  inc_inc _ h h' z := by
    rw [← Mor.seq_push, v.slide_seq_slide le_rfl h le_rfl h']
  rk_inc_inf ht h z u := by
    rw [← Mor.push_inf_pull, s.slide_prefix_pull_sp ht h]
    exact R.deg_push_of_monic (v.slide_prefix_monic ht h _) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

open Ledger

section

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    {p : ScorePair L M} {u : L} {v : M}

def aftCost (d : L → EReal) (u : L) (z : Aft u) := d z.val - d u

def above (h : p.cut u v) : ScorePair (Aft u) (Aft v) :=
  p.project (aft u) (aft v) h

lemma rel.above (h : p.cut u v) {x y} (hx : p.rel x y) :
    (p.above h).rel ((aft u).score x) ((aft v).score y) := hx.project h

end

namespace Resonant

variable {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    {K : GField} {A : Palette R K} {w : FinPlace K → ℝ}
    {S : AR w} {X : S.C} {Y : R.Bundle}
    {p : ScorePair (Sb (S.gen X)) Y.Cut} (e : p.Resonant S X A Y)
    {u v} (h : p.cut u v)

include e

lemma aft_costs :
    (p.above h).Costs (aftCost (S.d X) u) (aftCost Y.d v) := by
  intro a b hab
  have hab' : p.cut a.val b.val :=
    (project_cut_iff (q := aft u) (q' := aft v) h).mp hab
  unfold aftCost above
  erw [project_ratio, (e.costs hab').2,(e.costs h).2,
    ← EReal.coe_toReal (S.d_ne_top _ _) (e.costs hab').1,
    ← EReal.coe_toReal (S.d_ne_top _ _) (e.costs h).1]
  simp only [← EReal.coe_sub, ← EReal.coe_mul,mul_sub]
  exact ⟨EReal.coe_ne_bot _,trivial⟩

variable (i : FinPlace K) [(A.spec i).Good]

lemma aft_bills :
    (p.above h).Bills (over (S.prefixVista i X) u).bill
      (fun y b => (over ((A.spec i).prefixVista Y) v).bill y b / (A.place i).weight) := by
  refine (e.bills i).project (q := aft u) (q' := aft v) h
    (aftProjection (S.prefixVista i X) u).bills ?_
  intro x y hx hy hx0 hy0 z
  simp only [Arith.Specialization.bill, ← sub_div]
  exact ((aftProjection ((A.spec i).prefixVista Y) v).bills x y hx hy hx0 hy0 z).div_const _

lemma send_eq_iff [RankCC ((A.place i).Lat Y)] {s : S.Stationary}
    (Q : S.Room s i X) {x y x' y'} (hx : p.rel x y) (hx' : p.rel x' y') :
    Q.prism.send x = Q.prism.send x' ↔
      ((A.spec i).prism Y).send y = ((A.spec i).prism Y).send y' :=
  (e.prism_bills i Q).send_eq_send_iff hx hx'

end Resonant
end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair
