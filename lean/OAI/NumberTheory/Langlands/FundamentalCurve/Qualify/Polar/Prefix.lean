module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow

/-!
# Prefix curves in evaluation windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar

open ArithmeticIntersections Arith Set Filter Topology
open scoped Ac
variable {R : Arith} {v : Place R} {A : R.Bundle} {d : ℝ}

/-- Evaluation window type. The mark at s is a prefix of length d−s. -/
abbrev Win (v : Place R) (d : ℝ) (A : R.Bundle) :=
  Sb (v.reduce (-d) 0 A.obj)

def mark (v : Place R) (d : ℝ) (A : R.Bundle) (s : ℝ) : Win v d A :=
  (v.slide (-d) 0 (-s) 0 A.obj).ker

def length (e : v.Eval) (E : Win v d A) (s : ℝ) : ℝ :=
  e.len (E ⊓ mark v d A s).obj

theorem mark_anti {s t : ℝ} (h : s ≤ t) (h' : t ≤ d) :
    mark v d A t ≤ mark v d A s := by
  unfold mark
  rw [← v.slide_seq_slide (neg_le_neg h') le_rfl (neg_le_neg h) le_rfl, Mor.ker_seq]
  exact Mor.ker_le_pull ..

theorem mark_zero (h : 0 ≤ d) : mark v d A 0 = ⊤ := by
  unfold mark
  rw [v.slide_zero (neg_le_neg h) le_rfl (by simp)]
  simp

theorem mark_end : mark v d A d = ⊥ := by
  unfold mark
  rw [v.slide_self]
  simp

theorem length_cap (e : v.Eval) (E : Win v d A) {s t : ℝ} (h : s ≤ t) (h' : t ≤ d) :
    length e (E ⊓ mark v d A s) t = length e E t := by
  rw [length, length, inf_assoc, inf_eq_right.mpr (mark_anti h h')]

theorem length_end (e : v.Eval) (E : Win v d A) : length e E d = 0 := by
  rw [length, mark_end, inf_bot_eq]
  exact e.subrank_bot (v.isLocal_reduce ..)

def Presented (E : Win v d A) {Q} (f : Mor A.obj Q) : Prop :=
  f.Epic ∧ (v.reduce (-d) 0).sub f.ker = E

theorem exists_presented (E : Win v d A) :
    ∃ U : Sb A.obj, Presented E U.proj := by
  obtain ⟨U, h⟩ := v.reduce_surjective (-d) 0 A.obj E
  exact ⟨U, U.short.epic, by rwa [Sb.ker_proj]⟩

variable [TraceKit R]

theorem Presented.length_eq (e : v.Eval) {E : Win v d A} {Q} {f : Mor A.obj Q}
    (h : Presented E f) {s} (hs : s ∈ Icc 0 d) :
    length e E s = e.trace Q s - A.rank * s + e.len E.obj := by
  let g := v.slide (-d) 0 (-s) 0 A.obj
  have hex := e.subrank_exchange (v.isLocal_reduce ..) (v.isLocal_reduce ..) g E ⊥
  rw [sup_bot_eq, Mor.pull_bot, e.subrank_bot, add_zero,
    e.subrank_apply, e.subrank_apply, e.subrank_apply] at hex
  have push : g.push E = (v.reduce (-s) 0).sub f.ker := by
    rw [← h.2, AF.sub, AF.sub, ← Mor.range_seq, v.slide_nat,
      (v.slide_suffix_epic (neg_le_neg hs.2) 0 _).range_seq]
  have sh : ShortExactA (g.push E).incl ((v.reduce (-s) 0).map f) := by
    obtain ⟨ex, ep⟩ := v.reduce_rightExact (-s) 0
      (ExactA.iff_range.mpr f.ker.range_incl) h.1
    exact ⟨(g.push E).short.monic, ExactA.iff_range.mpr (by
      rw [Sb.range_incl, push]; exact ex.range), ep⟩
  have hh := e.len_exact (v.isLocal_reduce ..) sh
  rw [e.len_reduce, e.trace_bundle, e.len_reduce, zero_sub, neg_neg, max_eq_left hs.1] at hh
  change e.len (E ⊓ g.ker).obj = _
  linarith only [hex, hh]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Polar
