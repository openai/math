module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungPointCell
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import Mathlib.MeasureTheory.Integral.Average

/-!
# Height funds loss of prefixes
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
open _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Ac

section
variable {R : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen}

private theorem rent (hf : A.Rat B f) (ha : A.Neutral) (hb : B.Neutral)
    (U : Sb (A.im B f).quot) :
    R.deg U.obj ≤ - R.deg (A.domain B f).obj := by
  let i := A.im B f
  have h₁ := hb.obj.nonpos (i.proj.pull U)
  rw [R.deg_pull_of_epic i.proj_epic, Sb.ker_proj] at h₁
  have h₂ := ha.obj.nonpos ((A.src B f).push (A.tgt B f).ker)
  rw [R.deg_push_of_monic hf.src_monic] at h₂
  rw [← R.deg_iso hf.domainIso,
      R.deg_exact (A.tgt B f).short_factor,Bundle.range_tgt]
  change R.deg _ ≤ -(R.deg _ + R.deg i.obj)
  linarith



private theorem surplus [TraceKit R] {v : R.Place} (e : v.Eval)
    (X : R.C) {t : ℝ} (ht : 0 < t) :
    e.trace X t - R.rk X * t ≤ e.trace (R.tors X).obj t := by
  let D := Bundle.of (R.tors X).quot
  rw [sub_le_iff_le_add]
  refine (e.trace_short (R.tors X).short t).trans (add_le_add le_rfl ?_)
  change e.trace D.obj t ≤ _
  rw [e.trace_bundle, max_eq_left ht.le]
  apply mul_le_mul_of_nonneg_right _ ht.le
  rw [R.rk_exact (R.tors X).short]
  exact le_add_of_nonneg_left (R.rk_nonneg _)



private theorem cost [TraceKit R] (hf : A.Rat B f) {v : R.Place} (e : v.Eval)
    {t} (ht : 0 < t) :
    t * ((len _).rk f - e.q A B f t) ≤ e.trace (R.tors (A.im B f).quot).obj t := by
  refine le_trans (le_of_eq ?_) (surplus e _ ht)
  rw [← Point.obsRank_generic hf, Bundle.obsRank,
      Point.generic_apply, Point.generic_apply, Place.Eval.q, Place.Eval.reducedRank,
      ite_eq_left ht, e.trace_bundle, max_eq_left ht.le, mul_sub, mul_div_cancel₀ _ ht.ne']
  rw [Bundle.rank_eq_rk]
  ring

private theorem choose (v : R.Place) (S : Set v.Eval)
    (hS : 0 < v.law S) (w : v.weight = 1)
    (X : R.C) [IsTorsion X] (t) :
    ∃ e ∈ S, e.trace X t ≤ (v.law.real S)⁻¹ * R.deg X := by
  obtain ⟨e,he,k⟩ := exists_le_setAverage hS.ne' (measure_ne_top _ _)
    (v.integrable_len (v.reduce (-t) 0 |>.obj X)).integrableOn
  rw [setAverage_eq,smul_eq_mul] at k
  refine ⟨e,he,k.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  refine (setIntegral_le_integral (v.integrable_len _)
    (Filter.Eventually.of_forall (fun e => e.len_nonneg _))).trans ?_
  rw [v.integral_len (v.isLocal_reduce ..), Place.len, w, div_one]
  exact v.deg_reduce_le_deg ..

end

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) [L.CoreScores] {X Y : B.R.NG} {f : Mor X Y}

private theorem compare {v} (x : L.CompactPt) (e : (B.compact v).Eval) (k : x.label = v)
    (h : L.tangent e = x.point) (hf : (s L).rat f) (t) :
    (s L).q x.pt t f = e.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) t := by
  subst v
  exact L.q_eval hf x e h t

theorem mean [L.CompactLaws] [TraceKit B.R] (w : ∀ v, (B.compact v).weight = 1) :
    L.wires.MeanBound where
  mean_bound U hU nU := by
    obtain ⟨x,hx⟩ := show ∃ x : L.CompactPt, x ∈ U from nU
    let v := x.label
    let S := L.compactPt v ⁻¹' U
    have hS := (hU.preimage (L.continuous_compactPt v)).measure_pos (B.compact v).law
      (show S.Nonempty from ⟨x.eval, show _ ∈ U from (x.compactPt_eval.symm ▸ hx)⟩)
    have h : 0 < ((B.compact v).law.real S)⁻¹ :=
      inv_pos.mpr (ENNReal.toReal_pos hS.ne' (measure_ne_top _ _))
    refine ⟨_,h,?_⟩
    intro X Y f hf t ht
    have r := (hf x hx).rat
    let I := ((B.R.ofNG X).im (B.R.ofNG Y) (B.R.ng.map f)).quot
    obtain ⟨e,he,k⟩ := choose (B.compact v) S hS (w v) (B.R.tors I).obj t
    refine ⟨L.compactPt v e,he,?_⟩
    change t * ((s L).rank f - (s L).q (L.compactPt v e).pt t f) ≤ _
    rw [compare L _ e (L.label_compactPt ..) (L.point_compactPt v e).symm r t,rank]
    refine ((cost (ambient r) e ht).trans k).trans
      (mul_le_mul_of_nonneg_left ?_ h.le)
    exact rent (ambient r) (B.R.neutral_ofNG X) (B.R.neutral_ofNG Y) _
