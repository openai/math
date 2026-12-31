module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.PrefixDist
public import OAI.NumberTheory.Langlands.RankedGrade

/-!
# Distance on a depth grade
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith

variable [TangentAPI] [GermSpecAPI] {R : Arith} (A : R.Bundle)
variable {P : PrimePlaces R} {γ : ReturnGerm P}

theorem grade_dist (hg : γ.Good) (X Y : ℝ → A.Cut)
    {u a b} (ha : 0 ≤ a) (ab : a ≤ b) (bu : b ≤ u) :
    dist (grCut (γ.mark A u b) (γ.mark A u a) (γ.bar A u X))
      (grCut (γ.mark A u b) (γ.mark A u a) (γ.bar A u Y)) =
      dist (γ.bar A (b-a) X) (γ.bar A (b-a) Y) := by
  have step (X) : γ.inflate A u b (γ.bar A b X ⊓ γ.mark A b a) =
      grCut (γ.mark A u b) (γ.mark A u a) (γ.bar A u X) := by
    rw [(γ.project_gc A u b).galois.u_inf, hg.inflate_bar _ bu,
      γ.inflate_mark _ bu, min_eq_right ab, grCut_alt (γ.mark_anti A u ab)]
  rw [← step, ← step, γ.dist_inflate _ bu, prefix_dist _ hg _ _ ha ab]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
