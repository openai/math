module

public import OAI.NumberTheory.Langlands.ArithSSQ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationShort
public import OAI.NumberTheory.Langlands.SatMonoReduce

/-! # Strict subquotient presentations in windows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good]
variable (a b : ℝ) (X Y : R.Bundle) {f : Mor X.obj Y.obj}

lemma sp_push_sat (hf : f.SatMono) (U : X.Cut) :
    s.sp a b Y ((X.map Y f).push U) = ((v.reduce a b).map f).push (s.sp a b X U) := by
  have := hf.bundle
  exact s.sp_push_short _ _ _ _ (.of f.range.quot) ⟨hf.monic,f.exact_range,f.range.proj_epic⟩ _

end Specialization

namespace SSQ

variable {X X' Y Y' : R.Bundle} (q : SSQ X Y)

def win (v : R.Place) (a b : ℝ) : Sq (v.reduce a b X.obj) (v.reduce a b Y.obj) :=
  .span _ _ (q.sat.reduce_monic ..) ((v.reduce_rightExact a b).map_epic q.epic)

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.win {q : SSQ X Y} {r : SSQ X' Y'} {f g}
    (h : q.obj.Square r.obj f g) (v : R.Place) (a b : ℝ) :
    (q.win v a b).Square (r.win v a b) ((v.reduce a b).map f) ((v.reduce a b).map g) := by
  obtain ⟨e,he,he'⟩ := h.middle
  refine Sq.square_span ((v.reduce a b).map e) ?_ ?_
  · rw [← AF.map_seq, ← AF.map_seq, he]
  · rw [← AF.map_seq, ← AF.map_seq, he']

variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)

lemma sp_pull (U : Y.Cut) :
    s.sp a b X (q.gen.pull U) = (q.win v a b).pull (s.sp a b Y U) := by
  rw [gen_pull, s.sp_push_sat _ _ _ _ q.sat, s.sp_pull_epic _ _ _ _ q.epic, win, Sq.span_pull]

lemma sp_hi :
    s.sp a b X q.gen.hi = (q.win v a b).hi := by
  rw [← Sq.pull_top, sp_pull, s.sp_top, Sq.pull_top]

lemma sp_lo :
    s.sp a b X q.gen.lo = (q.win v a b).lo := by
  rw [← Sq.pull_bot, sp_pull, s.sp_bot, Sq.pull_bot]

end SSQ
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
