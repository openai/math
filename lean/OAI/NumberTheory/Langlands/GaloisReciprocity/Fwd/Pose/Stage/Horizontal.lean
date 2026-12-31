module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Alignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Scalar horizontality

The trivial motion, hence real time shifts. Interface `Stage.Stable`: scalar
action laws, and that slot trajectories are scalar horizontal. Used especially
to compare high rectangles and their shifts.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

/-- Sample for scalar horizontality. -/
abbrev scalar : Sample d.P Unit := (PrimeMotion.trivial d.P Unit Set.univ).sample

/-- Scalar motion by time. -/
def timeZ (t : ℝ) : TimeGroup Unit := (Multiplicative.ofAdd t,1)

/-- Horizontal trajectory of cuts on a neutral. -/
structure Horizontal (A : d.R.Bundle) (x : ℝ → A.Cut) : Prop where
  core : d.scalar.Core A (x 0)
  shift (t) : d.scalar.act A (timeZ t) (x 0) = x t

class Stable : Prop where
  action : d.scalar.Action
  slot {B : Box d.L} {n} (fit : B.mass ≤ (d.T n).width) :
    d.Horizontal (d.base n) (fun t => (d.T n).slot (B.shift t))

theorem stable_of_action [EvalRank] [TangentAPI] (act : d.scalar.Action) : d.Stable where
  action := act
  slot {_ n} fit :=
    have h := slot_core (d.valid n) (d.v.cheap n) d.pvU d.v.cofinite fit d.scalar
    ⟨h.core_one, fun t => (act.eq_act h (timeZ t)).symm⟩

variable [d.Stable]

theorem action : d.scalar.Action := Stable.action

theorem horizontal_slot {B : Box d.L} {n} (fit : B.mass ≤ (d.T n).width) :
    d.Horizontal (d.base n) (fun t => (d.T n).slot (B.shift t)) := Stable.slot fit

theorem horizontal_clear {A : d.R.Bundle} (hA : A.Neutral) {x} (hx : A.Clear x) :
    d.Horizontal A (fun _ => x) := ⟨d.action.core_clear hA hx, fun _ => d.action.act_clear hA hx _⟩

namespace Horizontal

variable {d} {A B : d.R.Bundle} {x y : ℝ → A.Cut}

omit [d.Stable] in
theorem neutral (h : d.Horizontal A x) : A.Neutral := h.core.neutral

omit [d.Stable] in
theorem continuous (h : d.Horizontal A x) : Continuous x :=
  (h.core.continuous.comp (show Continuous timeZ by unfold timeZ; fun_prop)).congr
    (fun t => h.shift t)

theorem rank (h : d.Horizontal A x) (t) : rk (x t) = rk (x 0) := by
  rw [← h.shift, d.action.rk_act h.core]

theorem dist_eq (h : d.Horizontal A x) (k : d.Horizontal A y) (t) :
    dist (x t) (y t) = dist (x 0) (y 0) := by
  rw [← h.shift, ← k.shift, d.action.dist_act h.core k.core]

theorem gap_eq (h : d.Horizontal A x) (k : d.Horizontal A y) (t) :
    gap (x t) (y t) = gap (x 0) (y 0) := by
  rw [← h.shift, ← k.shift, d.action.gap_act h.core k.core]

theorem inf (h : d.Horizontal A x) (k : d.Horizontal A y) :
    d.Horizontal A (fun t => x t ⊓ y t) where
  core := d.action.core_inf h.core k.core
  shift t := by rw [d.action.act_inf h.core k.core, h.shift, k.shift]

theorem sup (h : d.Horizontal A x) (k : d.Horizontal A y) :
    d.Horizontal A (fun t => x t ⊔ y t) where
  core := d.action.core_sup h.core k.core
  shift t := by rw [d.action.act_sup h.core k.core, h.shift, k.shift]

theorem push (h : d.Horizontal A x) (hb : B.Neutral)
    {f : Mor A.gen B.gen} (hf : A.Integral B f) :
    d.Horizontal B (fun t => f.push (x t)) where
  core := d.action.core_push h.core hb hf
  shift t := by rw [d.action.act_push h.core hb hf, h.shift]

theorem tRight (h : d.Horizontal A x) (hb : B.Neutral) :
    d.Horizontal (A.tensor B) (fun t => (tRight B.gen).sub (x t)) where
  core := d.action.core_tRight h.core hb
  shift t := by rw [d.action.act_tRight h.core hb, h.shift]

theorem tLeft (h : d.Horizontal A x) (hb : B.Neutral) :
    d.Horizontal (B.tensor A) (fun t => (tLeft B.gen).sub (x t)) where
  core := d.action.core_tLeft h.core hb
  shift t := by rw [d.action.act_tLeft h.core hb, h.shift]

theorem tensor (h : d.Horizontal A x) {w} (k : d.Horizontal B w) :
    d.Horizontal (A.tensor B) (fun t => (x t).tensor (w t)) := by
  simp only [Sb.tensor_eq_inf]
  exact (h.tRight k.neutral).inf (k.tLeft h.neutral)

theorem of_approx (approx : ∀ ε : ℝ, 0 < ε →
    ∃ y, d.Horizontal A y ∧ ∀ t, dist (x t) (y t) ≤ ε) : d.Horizontal A x := by
  have core : d.scalar.Core A (x 0) := by
    apply (d.action.closed A).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨y,k,near⟩ := approx _ (half_pos he)
    exact ⟨y 0, k.core, (near 0).trans_lt (half_lt_self he)⟩
  refine ⟨core, fun t => ?_⟩
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨y,k,near⟩ := approx _ (half_pos he)
  rw [zero_add, ← add_halves ε]
  refine (dist_triangle _ (y t) _).trans (add_le_add ?_ ?_)
  · rw [← k.shift t,d.action.dist_act core k.core]
    exact near 0
  · exact (dist_comm ..).trans_le (near t)

end Horizontal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
