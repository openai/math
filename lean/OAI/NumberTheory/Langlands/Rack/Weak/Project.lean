module

public import OAI.NumberTheory.Langlands.Rack.Weak
public import Mathlib.Topology.UniformSpace.UniformConvergence
import OAI.NumberTheory.Langlands.LMS.GradingRules
import OAI.NumberTheory.Langlands.Convergence

/-!
# Jensen inequalities for projected ranks survive harmonic grading

At a single level of generators, one may have a family of sections
closed under basic operations **but not constants**.
We need a route from tests on those sections to joint tests (including
*all* constant inputs).

The criterion is Jensen on all (isomorphic) projected ranks. Under
passing to a grade, if we know rank on the grade remains harmonic,
the criterion survives. For a first grade this is simply stacking
projections. For last grade, use rank conservation to dualize the
criterion to reversed Jensen on all last grades.

Next file closes under constants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Rack.Weak
open Filter Topology

variable {C : Ac} [Tensor C] [Rows C]

variable {S : LMS C} {Ω : Type*} (J : JensenTest Ω)
  {A B : Row C}

/-- First-grade Jensen test on every decomposition. -/
def Probe (x : Ω → S A) : Prop :=
  ∀ {B D} (h : Row.Same B D) (e : A.Iso h.sum),
    0 ≤ deflect J (fun s => S.proj h (S.act e (x s)))

/-- Derived families, using harmonic grading and limits only. -/
inductive Derive (g : Gens S Ω) : ∀ {A}, (Ω → S A) → Prop
  | basic {A : Row C} {x} (hx : x ∈ g A) : Derive g x
  | act {A B : Row C} {x} (hx : Derive g x) (e : Row.Iso A B) : Derive g (fun s => S.act e (x s))
  | proj {A B : Row C} (h : Row.Same A B) {x} (hx : Derive g x)
      (eqn : deflect J (fun s => S.proj h (x s)) = 0) : Derive g (fun s => S.proj h (x s))
  | rest {A B : Row C} (h : Row.Same A B) {x} (hx : Derive g x)
      (eqn : deflect J (fun s => S.rest h (x s)) = 0) : Derive g (fun s => S.rest h (x s))
  | limit {A : Row C} {x : ℕ → Ω → S A} {y} (hx : ∀ n, Derive g (x n))
      (lim : TendstoUniformly x y atTop) : Derive g y

/-- Generators admitting the initial criterion. -/
structure Start (g : Gens S Ω) : Prop extends Basis J g where
  probe {A : Row C} {x} : x ∈ g A → Probe J x

lemma deflect_const (x : S A) : deflect J (fun _ => x) = 0 := by
  simp [deflect]

lemma deflect_act (e : A.Iso B) (x : Ω → S A) :
    deflect J (fun s => S.act e (x s)) = deflect J x := by simp [deflect]

lemma tendsto_deflect {x : ℕ → Ω → S A} {y} (lim : TendstoUniformly x y atTop) :
    Tendsto (fun n => deflect J (x n)) atTop (𝓝 (deflect J y)) := by
  have h := BTMetric.lipschitz_rk.uniformContinuous.comp_tendstoUniformly lim
  exact (J.source.tendsto_uniform h).sub (h.tendsto_at J.center)

lemma deflect_linear {D : Row C} {a b d : ℝ} {x : Ω → S A} {y : Ω → S B} {z : Ω → S D}
    (eqn : ∀ s, d * rk (z s) = a * rk (x s) + b * rk (y s)) :
    d * deflect J z = a * deflect J x + b * deflect J y := by
  simp only [deflect, mul_sub]
  rw [← Mean.const_mul, funext eqn, Mean.add, Mean.const_mul, Mean.const_mul, eqn]
  ring

variable {J} {g : Gens S Ω} {x : Ω → S A}

lemma Derive.defect (hx : Derive J g x) (G : Start J g) :
    deflect J x = 0 := by
  induction hx with
  | basic mem => exact G.defect mem
  | act _ _ ih => rw [deflect_act, ih]
  | proj _ _ eqn => exact eqn
  | rest _ _ eqn => exact eqn
  | limit _ lim ih =>
    exact tendsto_nhds_unique (tendsto_deflect J lim) (by simpa only [ih] using tendsto_const_nhds)

lemma flip {x : Ω → S B} (eqn : deflect J x = 0) {E} (h : A.Same E) (e : B.Iso h.sum) :
    (0 ≤ deflect J (fun s => S.proj h (S.act e (x s)))) ↔
      deflect J (fun s => S.rest h (S.act e (x s))) ≤ 0 := by
  have a := deflect_linear J (fun s => (S.rk_grading h (S.act e (x s))).symm)
  rw [deflect_act,eqn,mul_zero] at a
  rw [← mul_nonneg_iff_of_pos_left A.dim_pos, ← neg_nonneg,
    ← mul_nonneg_iff_of_pos_left E.dim_pos (b := -_)]
  constructor <;> intro <;> linarith

lemma Derive.probe (hx : Derive J g x) (G : Start J g) :
    Probe J x := by
  induction hx with
  | basic mem => exact G.probe mem
  | act _ e ih =>
    intro B F k f
    simpa only [LMS.act_trans] using ih k (e.trans f)
  | @proj D E h _ _ _ ih =>
    intro B F k f
    have l : F.Same E := k.right.trans (f.same.symm.trans h)
    simp_rw [← S.proj_act_sum h f (.refl E), S.proj_proj k l, ← S.act_trans]
    exact ih _ _
  | @rest D E h _ hz eqn ih =>
    intro B F k f
    apply (flip eqn k f).mpr
    have l : D.Same B := h.trans (f.same.trans k.left.symm)
    simp_rw [← S.rest_act_sum h (.refl D) f, S.rest_rest l k, ← S.act_trans]
    exact (flip (hz.defect G) _ _).mp (ih _ _)
  | limit _ lim ih =>
    intro B F k f
    have t := ((S.lipschitz_proj k).uniformContinuous).comp_tendstoUniformly
      ((S.isometry_act f).uniformContinuous.comp_tendstoUniformly lim)
    exact ge_of_tendsto' (tendsto_deflect J t) (fun n => ih n k f)

end OAI.NumberTheory.Langlands.Rack.Weak
