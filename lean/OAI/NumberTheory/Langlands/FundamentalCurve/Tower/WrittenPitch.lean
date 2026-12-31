module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CofEstimate.GermPitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardWritten
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel.HorizontalTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain

/-!
# From scalar Lie pitch estimates to horizontality and back
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Langlands
open Langlands.ArithmeticIntersections Standard Filter Jet
open scoped Langlands.Ac

open Arith Langlands.TimeGroup Real
section
variable {B : Base} [B.R.NeutralTensor] {X Y : B.R.NG}

abbrev sheetOf (X Y : B.R.NG) := B.R.ofNG (bip X Y)

abbrev graze (f : Mor X Y) : (sheetOf X Y).Cut :=
  (B.R.ng.map f).graph

/-- Two graph formulas needed to compare with explicit families. -/
structure GraphPitch (B : Base) [B.R.NeutralTensor] : Prop where
  dist_le {X Y : B.R.NG} (f g : Mor X Y) :
    dist (graze f) (graze g) ≤ 2 * B.R.rkNG (f - g)
  win {X Y : B.R.NG} {f g : Mor X Y} {p} (e : B.P.Eval p)
    (hf : 0 ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) f)
    (hg : 0 ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) g)
    {d : ℝ} (hd : 0 < d) :
    e.winDist (B.P.spec p) (sheetOf X Y) d (graze f) (graze g) =
      2 * e.q (B.R.ofNG X) (B.R.ofNG Y) (f-g) d

variable (T : Tower B)
abbrev pathOf (f : ℝ → Mor X Y) (z : T.low.Z) := graze (f z.1.toAdd)

omit [B.R.NeutralTensor] in
private theorem pitch_time (p) (k : T.low.K) (z : T.low.Z) (j : ℤ) :
    (z * pitch p k ^ j).1.toAdd = z.1.toAdd + j * log p.val := by
  simp [pitch,logPrime]

variable {T} {f : ℝ → Mor X Y}
variable {S : Retained} (cs : Sᶜ.Finite) (gp : GraphPitch B)

section
variable (T) (w : Written S f)
include w

private theorem cheapPath (z : T.low.Z) :
    (sheetOf X Y).Cheap (fun n => T.pathOf f (z * tauBack n)) := by
  obtain ⟨c,b⟩ := w.pole
  have lim : Tendsto (fun n : ℝ => c * exp (z.1.toAdd + -n)) atTop (nhds 0) := by
    simp only [exp_add, ← mul_assoc]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c * exp z.1.toAdd))
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn
  use T.pathOf f (z * tauBack n)
  refine ⟨(dist_self _).le.trans hε.le,?_⟩
  have eq := Bundle.Rat.d_graph (w.rat (z * tauBack n).1.toAdd)
  apply le_trans _ eq.ge
  apply EReal.coe_le_coe
  rw [zero_sub]
  exact neg_le.mp ((b _).trans hn.le)

include gp

private theorem unif : UniformContinuous fun t => graze (f t) := by
  rw [Metric.uniformContinuous_iff]
  intro ε h
  obtain ⟨δ,d,k⟩ := w.uniform _ (half_pos h)
  refine ⟨_, d, fun {t u} v => (gp.dist_le ..).trans_lt ?_⟩
  linarith [k t u v]

include cs

private theorem estimate_path :
    CofEstimate (T.motion ⊥) (sheetOf X Y) (T.pathOf f) := by
  obtain ⟨V,k,a⟩ := w.pitch
  refine ⟨V ∩ S, inter_mem k cs,fun ε h => ?_⟩
  obtain ⟨c,pos,b⟩ := a _ (half_pos h)
  refine ⟨_,pos,?_⟩
  rintro p ⟨hp,m⟩ e z j u d hd ds
  obtain ⟨l,_,zero,lo⟩ := w.depth p
  have dg (t) : 0 ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) (f t) := by
    simpa [zero m] using! lo t e
  change T.low.Z at z
  unfold pathOf
  erw [pitch_time T p _ z j, gp.win e (dg _) (dg _) hd]
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0 : ℝ)<2)]
  apply b p hp e _ j d hd
  erw [← pitch_time T p ((T.motion ⊥).h p e) z j]
  exact ds

theorem graph_horizontal [SingleLevelActionAPI] [TangentAPI] [B.Valid] [T.Valid] :
    T.low.D.sub.mem (X := (show B.R.N from bip X Y)) (graze (f 0)) ∧
    ∀ z, T.pathOf f z = T.low.D.eval z (X := (show B.R.N from bip X Y)) (graze (f 0)) := by
  have l := Valid.level (T := T) ⊥
  obtain ⟨_,_,_,ph⟩ := l.hasWitness
  have hu := unif gp w
  refine (l.horizontal_test (bip X Y) (graze (f 0)) (T.pathOf f)).mp
    ⟨rfl, hu.continuous.comp (continuous_fst.toAdd), cheapPath T w,
      (estimate_path T cs gp w).matching ph.motion.places ?_⟩
  intro z ε h
  obtain ⟨δ,d,k⟩ := Metric.uniformContinuous_iff.mp hu ε h
  filter_upwards [continuous_fst.toAdd.continuousAt.eventually (Metric.eventually_nhds_iff_ball.mpr
    ⟨δ,d,Set.Subset.refl (Metric.ball z.1.toAdd δ)⟩)] with y hy n
  exact (k (show dist (y.1.toAdd + -n) (z.1.toAdd + -n) < δ from
    (dist_add_right ..).trans_lt hy)).le

end

end

variable {B : Base} [B.Valid] [B.R.Ambient] {X Y : B.R.NG} {T : Tower B} [T.Valid]
  [MotionAPI] [SetupAPI] [SingleLevelActionAPI]

variable {f : ℝ → Mor X Y} {S : Retained} (cs : Sᶜ.Finite) (gp : GraphPitch B)

private theorem horizontal_estimate
    (mem : T.low.D.sub.mem (X := (show B.R.N from bip X Y)) (graze (f 0)))
    (eqn : ∀ z, T.pathOf f z = T.low.D.eval z (X := (show B.R.N from bip X Y)) (graze (f 0))) :
    CofEstimate (T.motion ⊥) (sheetOf X Y) (T.pathOf f) := by
  have l := Valid.level (T := T) ⊥
  obtain ⟨_,_,full,ph⟩ := l.hasWitness
  have m := (l.sampleAction.D_mem (X := (show B.R.N from bip X Y)) (graze (f 0))).mp mem
  have eq : T.pathOf f = fun z => (T.motion ⊥).sample.act (sheetOf X Y) z (graze (f 0)) :=
    funext fun z => (eqn z).trans (l.sampleAction.D_eval (X := (show B.R.N from bip X Y)) z _)
  rw [eq]
  exact ⟨_, Valid.retained_cofinite _, phase_estimate ph full m⟩

include gp cs

theorem horizontal_pitch
    (mem : T.low.D.sub.mem (X := (show B.R.N from bip X Y)) (graze (f 0)))
    (eqn : ∀ z, T.pathOf f z = T.low.D.eval z (X := (show B.R.N from bip X Y)) (graze (f 0)))
    (lo : ∀ p ∈ S, ∀ (e : Evaluations B p) t, 0 ≤ e.depth (B.R.ofNG X) (B.R.ofNG Y) (f t)) :
    ∃ V ∈ cofinite, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ V, ∀ (e : Evaluations B p) (t : ℝ) (j : ℤ),
      let u := t + j * log p.val
      ∀ d : ℝ, 0 < d → d ≤ c * log p.val * min (exp t) (exp u) →
        e.q (B.R.ofNG X) (B.R.ofNG Y) (f t - f u) d ≤ ε := by
  obtain ⟨V,hv,k⟩ := horizontal_estimate mem eqn
  refine ⟨V ∩ S, inter_mem hv cs, fun ε pos => ?_⟩
  obtain ⟨c,a,b⟩ := k _ (mul_pos zero_lt_two pos)
  refine ⟨_,a,?_⟩
  rintro p ⟨hp,m⟩ e t j u d hd ds
  apply le_of_mul_le_mul_left _ zero_lt_two
  erw [← gp.win e (lo p m e t) (lo p m e u) hd]
  let z : T.low.Z := (Multiplicative.ofAdd t,1)
  have r : u = _ := (pitch_time T p ((T.motion ⊥).h p e) z j).symm
  rw [r] at ds ⊢
  exact b p hp e z j hd ds
