module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Feature
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Leaf ranks and regularity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open _root_.MeasureTheory Filter

namespace Input

open Combinatorics.Langlands

def leaf_profile (f : Profile G) : Input A G → Profile G
  | .step g => f ⊓ g
  | .fixed _ | .jet _ => f

def weight : Input A G → ℝ
  | .step _ => A.rank
  | .jet Y | .fixed Y => A.rank - rk Y

variable {s : Sample P G} {x : Input A G} {l : t.Label G}
variable {p : Jet.Port L} {w : ℝ} {f : Profile G}

theorem generic_leaf (g : Jet.GenericLaws l s) (fit : p.Fits w f) (ok : x.OK s) :
    gap ⊤ (feature l s p w f x) = t.mult * (x.leaf_profile f).mass * x.weight := by
  rw [gap, top_inf_eq]
  have den (q : Profile G) (hq : p.Fits w q) :
      rk (p.D l w q A) = A.rank * ((p.S t w).rank - t.mult * q.mass) := by
    rw [Jet.Port.D,Sb.rk_tLeft_sub,g.packet.rank hq]
    rfl
  rw [show rk (⊤ : (A.tensor (p.S t w)).Cut) = (A.tensor (p.S t w)).rank from Sb.rk_top _,
    show (A.tensor (p.S t w)).rank = A.rank * (p.S t w).rank from R.rank_tensor ..]
  cases x with
  | step q =>
    rw [show feature _ _ _ _ _ _ = p.D l w (f ⊓ q) A from rfl,
      den _ (fit.mono inf_le_left),leaf_profile,weight]
    ring!
  | jet Y =>
    rw [feature,globalCut,(g.lift fit).rank ok,den _ fit,leaf_profile,weight]
    ring!
  | fixed X =>
    change _ - rk (X.boxPlus (p.F l w f)) = _
    rw [Sb.rk_boxPlus, g.packet.rank fit, leaf_profile, weight]
    ring!

variable {γ : ReturnGerm P} (a : s.Action)

include a in
omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem local_leaf [GermSpecAPI] (hg : γ.Good) (ok : x.OK s) (f : Profile G) (z) :
    gap ⊤ ((x.localProbe s γ z).window γ (f z * scale z)) =
      x.leaf_profile f z * x.weight * scale z := by
  have nn (f : Profile G) := mul_nonneg (f.nonneg_apply z) (scale_pos z).le
  rw [gap, top_inf_eq, γ.rk_top, max_eq_left (nn f)]
  cases x with
  | fixed X =>
    rw [localProbe, probe, Probe.window, hg.rk_bar_const, max_eq_left (nn f), leaf_profile, weight]
    ring
  | jet Y =>
    rw [localProbe, probe, Probe.window, hg.rk_bar, max_eq_left (nn f), leaf_profile, weight]
    simp_rw [a.rk_act ok]
    rw [γ.lim_const]
    ring
  | step g =>
    rw [localProbe, probe, Probe.window_mark, γ.rk_mark, max_eq_left (nn f), leaf_profile, weight,
      max_eq_left (le_min (nn f) (nn g)), ← min_mul_of_nonneg _ _ (scale_pos z).le]
    change _ = min (f z) (g z) * A.rank * scale z
    ring

include a in
omit [CompactSpace G] in
theorem regular (ok : x.OK s) (γ : ReturnGerm P) :
    Probe.Regular (x.localProbe s γ) := by
  cases x with
  | step g => exact .marks (g.measurable.mul continuous_scale.measurable)
  | fixed X =>
    exact .cuts fun _ => Metric.equicontinuousAt_iff_right.mpr fun ε h => by simp [h]
  | jet Y =>
    apply Probe.Regular.cuts
    have h : s.Core A Y := ok
    intro z
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [h.continuous.continuousAt (x := z) (Metric.ball_mem_nhds _ hε)] with y hy n
    rw [mul_assoc y, mul_assoc z, a.act_mul h, a.act_mul h,
      a.dist_act (h.act_core _) (h.act_core _)]
    rw [dist_comm]
    exact hy

include a in
theorem fee_leaf [GermSpecAPI] (hg : γ.Good) (g : Jet.GenericLaws l s) (fit : p.Fits w f)
    {ι : Type} {X : ι → Input A G} (i) (ok : (X i).OK s) :
    fee l s p w f (.leaf i) X =
      t.mult * total γ f (.leaf i) (fun j => (X j).localProbe s γ) := by
  rw [fee,eval,LatExpr.eval_leaf,generic_leaf g fit ok, mul_assoc, Profile.mass, ← integral_mul_const,
    total]
  apply congrArg _
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    rw [density,colen, LatExpr.eval_leaf, local_leaf a hg ok, mul_div_cancel_right₀ _ (scale_pos z).ne']

end Input

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
