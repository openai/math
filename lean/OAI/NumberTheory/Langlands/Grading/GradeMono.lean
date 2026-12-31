module

public import OAI.NumberTheory.Langlands.GradeBasic
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankMono.RankMono
import OAI.NumberTheory.Langlands.GradeRank

/-!
# Grading as a rank-monotone map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Grading

variable [Measured C] [Fintype ι] [LinearOrder ι] (G : Grading X Y ι)

@[simp] theorem rk_grSub (A) : rk (G.grSub A) = rk A :=
  G.len_grSub (len C) A

/-- Upgrade the associated grading operation to a monotone rank map. -/
def rankMono : RankMono (Sb X) (Sb Y) where
  toFun := G.grSub
  monotone := G.grSub_mono
  map_top := G.grSub_top
  map_bot := G.grSub_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply := by simp

@[simp] theorem rankMono_apply (A) : G.rankMono A = G.grSub A := rfl

@[simp] theorem rankMono_scale : G.rankMono.scale = 1 := rfl

theorem gap_grSub (A B) : gap (G.grSub A) (G.grSub B) ≤ gap A B := by
  simpa using G.rankMono.gap_le A B

theorem dist_grSub (A B) : dist (G.grSub A) (G.grSub B) ≤ dist A B :=
  add_le_add (G.gap_grSub ..) (G.gap_grSub ..)

theorem dist_push (H : Grading Z W ι) (R : RelA X Z) (A) :
    dist (H.grSub (R.push A)) ((G.grRel H R).push (G.grSub A)) ≤
      (G.grRel H R).defect (len C) := by
  rw [Sb.dist_eq]
  exact sbDist_push ..

end Grading
end OAI.NumberTheory.Langlands
