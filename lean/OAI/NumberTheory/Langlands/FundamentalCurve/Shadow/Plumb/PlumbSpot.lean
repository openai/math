module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbStrict
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Testing a column at a window

If the image at a width 2t is jointly small, restrict the common
source so the column has depth at least 2t. The restriction
costs feel small at width t. Applied to a disjointly-supported
multiple, additivity of depth forces depth at least t.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

open ArithmeticIntersections Arith Step
open scoped Ac

variable {R : Arith} {v : Place R} {e : v.Eval}
variable [Spot R] [SlopeKit R] [Serre.Available.{0}]
variable {t : ℝ} {A B C : R.Bundle} {f : Mor A.gen B.gen} {g : Mor B.gen C.gen}

omit [Spot R] in
theorem q_seq_lower (hf : e.Strict A B f) (hg : e.Strict B C g) (ht : 0 < t) :
    e.q A B f t + e.q B C g t ≤ e.q A C (f ≫ₐ g) t + B.rank := by
  obtain ⟨w,hs,hw⟩ := e.exists_watch_trace ht.le
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_add,q_watch hf ht.le hw,q_watch hg ht.le hw,
    q_watch (sseq hf hg) ht.le hw,w.sp_seq (hw.symm ▸ hf.strictAt_trace _)
      (hw.symm ▸ hg.strictAt_trace _)]
  have hb : len w.D (w.F B.obj) = t * B.rank := by
    rw [w.rank_bundle,hs,B.rank_eq_rk]
  rw [← hb]
  exact (len _).le_rk_seq_add ..

omit [Serre.Available] in
private theorem shrink (hf : e.Strict A B f) (ht : 0 < t) :
    ∃ (D : R.Bundle) (j : Mor D.gen A.gen),
      e.Strict D A j ∧
      A.rank - e.q D A j t ≤ 2 * e.q A B f (2*t) ∧
      ((2*t:ℝ) : EReal) ≤ e.depth D B (j ≫ₐ f) := by
  let L := B.shift v (-(2*t))
  let U := A.domain L f
  let D := Bundle.of U.obj
  refine ⟨D,D.map A U.incl, e.spot.strict_integral (D.integral_map ..), ?_, ?_⟩
  · have tt := (mul_pos zero_lt_two ht).le
    have h := e.trace_le_loss U.quot t
    rw [target_loss e hf.rat tt, hf.loss, add_zero, raw_eq _ _ _ _ tt] at h
    have k := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg tt (e.spot.q_nonneg ..))).mp h
    rw [e.spot.q_map, Sb.range_incl, Place.Eval.reducedRank, ite_eq_left ht,
      TraceKit.trace_bundle, max_eq_left ht.le]
    rw [sub_le_comm, le_div_iff₀ ht]
    linarith
  · apply e.spot.le_depth.mpr
    have r : A.Rat L f := (rat_shift v _).mpr hf.rat
    apply e.spot.strict_integral
    have rat := (D.rat_map A U.incl).seq r
    apply rat.domain_eq_top.mp
    rw [r.domain_pre]
    exact top_unique (Mor.push_le_iff.mp (by rw [Mor.push_top,Sb.range_incl]))

variable {ι : Type}
variable (ht : 0 < t)
include ht


private theorem joint {g : ι → Mor B.gen C.gen}
    (hf : e.Strict A B f) (hg : ∀ i, e.Strict B C (g i)) (s : Finset ι) :
    ∃ (D : R.Bundle) (j : Mor D.gen A.gen),
      e.Strict D A j ∧
      e.q A B f t - e.q D B (j ≫ₐ f) t ≤ 2 * ∑ i ∈ s, e.q A C (f ≫ₐ g i) (2*t) ∧
      ∀ i ∈ s, ((2*t:ℝ) : EReal) ≤ e.depth D C ((j ≫ₐ f) ≫ₐ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨A,aid _, integral e ?_, ?_, by simp⟩
    · exact A.integral_aid
    · simp
  | @insert i s hi ih =>
    obtain ⟨D,j,sj,b,d⟩ := ih
    obtain ⟨E,k,sk,c,w⟩ := shrink (sseq (sseq sj hf) (hg i)) ht
    refine ⟨E,k ≫ₐ j,sseq sk sj,?_,?_⟩
    · rw [Mor.seq_assoc, Finset.sum_insert hi]
      have p := (q_seq sj (sseq hf (hg i)) (2*t)).trans (min_le_right ..)
      rw [← Mor.seq_assoc] at p
      linarith [q_seq_lower sk (sseq sj hf) ht]
    · intro n hn
      rw [Mor.seq_assoc k, Mor.seq_assoc k]
      rcases Finset.mem_insert.mp hn with rfl|hn
      · exact w
      · exact ((d _ hn).trans (le_add_of_nonneg_left
          (e.spot.strict_iff.mp sk))).trans (e.spot.depth_seq ..)


omit ht [SlopeKit R] [Serre.Available] in
private theorem depth_sum {r : EReal} {a : ι → Mor A.gen B.gen}
    (ha : ∀ i, r ≤ e.depth A B (a i)) (s : Finset ι) :
    r ≤ e.depth A B (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,e.spot.depth_zero]; exact le_top
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (ha _) ih).trans (e.spot.depth_add ..)

/-- Test a column supported away from `x`. `f` is a test restriction. -/
theorem detect [Fintype ι]
    {g : ι → Mor B.gen B.gen} {x : Mor C.gen C.gen}
    {a : ι → Mor (B.gen ⊗ₒ C.gen) (B.gen ⊗ₒ C.gen)}
    (hc : 0 < C.rank)
    (eqn : B.gen ◁ₐ x = ∑ i, g i ▷ₐ C.gen ≫ₐ a i)
    (hx : e.Strict C C x) (hg : ∀ i, e.Strict B B (g i))
    (ha : ∀ i, e.Strict (B.tensor C) (B.tensor C) (a i))
    (hf : e.Strict A B f)
    (small : 2 * ∑ i, e.q A B (f ≫ₐ g i) (2*t) < e.q A B f t) :
    (t : EReal) ≤ e.depth C C x := by
  obtain ⟨D,j,hj,q,d⟩ := joint ht hf hg Finset.univ
  have key :
      ((2*t:ℝ) : EReal) ≤ e.depth (D.tensor C) (B.tensor C) ((j ≫ₐ f) ⊗ₐ x) := by
    rw [← wr_seq_wl, eqn, Mor.seq_sum]
    apply depth_sum
    intro i
    rw [← Mor.seq_assoc, ← wr_seq]
    apply le_trans _ (e.spot.depth_seq _ (B.tensor C) _ _ _)
    apply le_trans _ (le_add_of_nonneg_right (e.spot.strict_iff.mp (ha i)))
    rw [e.spot.depth_wr (sseq (sseq hj hf) (hg i)).rat hc]
    exact d i (Finset.mem_univ _)
  have h := e.spot.q_tensor (sseq hj hf) hx ht ht
  rw [← two_mul, (e.spot.q_eq_zero (stensor (sseq hj hf) hx) (by positivity)).mpr key] at h
  apply (e.spot.q_eq_zero hx ht).mp
  refine le_antisymm ?_ (e.spot.q_nonneg ..)
  have p : 0 < e.q D B (j ≫ₐ f) t := by linarith
  exact nonpos_of_mul_nonpos_right h p

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Plumb

