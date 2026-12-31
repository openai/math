module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-!
# A tangent gap test using disjointness on a single window
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)

private theorem gap_bot {A : R.C} (hA : v.IsLocal A) (V : Sb A) :
    e.gap V ⊥ = e.len V.obj := by
  rw [Place.Eval.gap, inf_bot_eq, ← e.subrank_apply hA ⊥, e.subrank_bot, sub_zero]

private theorem pull_len {A B : R.C} (hA : v.IsLocal A) (hB : v.IsLocal B)
    {f : Mor A B} (hf : f.Monic) (V : Sb B) :
    e.len (f.pull V).obj ≤ e.len V.obj := by
  have h := e.gap_pull hA hB f V ⊥
  rwa [f.pull_bot, hf.ker, gap_bot e hA, gap_bot e hB] at h

/-- The tangent gap is maximal if specialization of the two cuts
is disjoint on some window: it remains disjoint on every short prefix. -/
theorem tangent_gap_of_disjoint [TangentAPI] [EvalRank]
    (s : Specialization v) [s.Good] (C : R.Bundle) (X Y : C.Cut)
    {a b : ℝ} (hab : a < b)
    (h : e.len (s.sp a b C X ⊓ s.sp a b C Y).obj = 0) :
    e.tanGap s C X Y = R.rank X.obj := by
  apply tendsto_nhds_unique (e.tendsto_tanGap s C X Y)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr hab)] with d hd
  obtain ⟨hd,hdb⟩ := hd
  have h1 : a ≤ a+d := by linarith
  have h2 : a+d ≤ b := by linarith
  have hw : width a (a+d) = d := by simp [width, hd.le]
  have len : e.len (s.sp a (a+d) C X ⊓ s.sp a (a+d) C Y).obj = 0 := by
    rw [← s.slide_prefix_pull_sp h1 h2, ← s.slide_prefix_pull_sp h1 h2, ← Mor.pull_inf]
    exact le_antisymm ((pull_len e (v.isLocal_reduce ..) (v.isLocal_reduce ..)
      (v.slide_prefix_monic h1 h2 _) _).trans_eq h) (e.len_nonneg _)
  have hh := e.winGap_duration s C a (a+d) X Y
  rw [Place.Eval.gap, len, e.len_sp, sub_zero, hw] at hh
  exact mul_left_cancel₀ hd.ne' hh

theorem suffix_shorter (s : Specialization v) [s.Good] (C : R.Bundle)
    (X Y : C.Cut) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    e.gap ⊤ (s.sp b c C X ⊔ s.sp b c C Y) ≤ e.gap ⊤ (s.sp a c C X ⊔ s.sp a c C Y) := by
  have h := e.gap_push (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    (v.slide a c b c _) ⊤ (s.sp a c C X ⊔ s.sp a c C Y)
  rwa [Mor.push_top, (v.slide_suffix_epic hab c C.obj).range, Mor.push_sup,
    s.slide_suffix_push_sp hab hbc, s.slide_suffix_push_sp hab hbc] at h

/-- Dual test: if two specializations fill one window upon evaluation, they fill
every short suffix. -/
theorem tangent_gap_of_cover [TangentAPI] (s : Specialization v) [s.Good] (C : R.Bundle)
    (X Y : C.Cut) {d : ℝ} (hd : 0 < d)
    (h : e.gap ⊤ (s.sp (-d) 0 C X ⊔ s.sp (-d) 0 C Y) = 0) :
    e.tanGap s C X Y = gap ⊤ Y := by
  rw [gap, top_inf_eq, ← e.tanGap_of_ge s C le_top]
  apply tendsto_nhds_unique (e.tendsto_tanGap s C X Y)
  apply (e.tendsto_tanGap s C ⊤ Y).congr'
  filter_upwards [Ioc_mem_nhdsGT hd] with t ht
  have h1 := neg_le_neg ht.2
  have h2 := neg_nonpos.mpr ht.1.le
  have hl := v.isLocal_reduce (-t) 0 C.obj
  have le := (suffix_shorter e s C X Y h1 h2).trans_eq h
  have eq := le.antisymm (e.gap_nonneg hl ..)
  rw [Place.Eval.gap, top_inf_eq, sub_eq_zero] at eq
  unfold Place.Eval.winGap
  rw [s.sp_top, e.gap_eq hl, e.gap_eq hl, top_sup_eq, eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
