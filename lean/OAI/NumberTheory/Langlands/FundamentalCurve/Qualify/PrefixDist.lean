module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Prefix of a germ bar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Set Filter Topology TimeGroup
open scoped Ac

variable [TangentAPI] {R : Arith} (A : R.Bundle)

private theorem prefix_dx {v : R.Place} (s : Specialization v) [s.Good]
    (e : v.Eval) {a b c} (ab : a ≤ b) (bc : b ≤ c)
    {d} (width_eq : width a b = width d c)
    (X Y : A.Cut) :
    e.dx (s.sp a c A X ⊓ (v.slide a c b c A.obj).ker)
      (s.sp a c A Y ⊓ (v.slide a c b c A.obj).ker) =
        e.dx (s.sp d c A X) (s.sp d c A Y) := by
  rw [← (v.slide_exact ab bc A.obj).range, ← s.slide_prefix_push_sp ab bc,
    ← s.slide_prefix_push_sp ab bc, e.dx_monic (v.isLocal_reduce ..) (v.isLocal_reduce ..)
      (v.slide_prefix_monic ab bc A.obj),
    e.winDist_duration, e.winDist_duration, width_eq]

variable [GermSpecAPI] {P : PrimePlaces R} {γ : ReturnGerm P}

theorem prefix_dist (hg : γ.Good) (X Y : ℝ → A.Cut)
    {b a} (ha : 0 ≤ a) (le : a ≤ b) :
    dist (γ.bar A b X ⊓ γ.mark A b a) (γ.bar A b Y ⊓ γ.mark A b a) =
      dist (γ.bar A (b-a) X) (γ.bar A (b-a) Y) := by
  rw [ReturnGerm.mark_cutOf, min_eq_right le]
  unfold ReturnGerm.bar ReturnGerm.specialize
  rw [← ReturnGerm.cutOf_inf, ← ReturnGerm.cutOf_inf]
  refine tendsto_nhds_unique_of_eventuallyEq ((γ.depthValid A _).tendsto_dist ..)
    ((γ.depthValid A _).tendsto_dist ..) ?_
  filter_upwards [hg.eventually_spec] with i hi
  let p := i.2.1
  refine congrArg (· / deltaPrime p) (prefix_dx A (P.spec i.2.1) i.2.evaluation
    (depthLo_anti p le) (depthLo_nonpos p ha) (d := depthLo p (b-a)) ?_ _ _)
  unfold width depthLo
  congr 1
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
