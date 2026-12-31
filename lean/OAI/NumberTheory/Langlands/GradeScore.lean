module

public import OAI.NumberTheory.Langlands.Grading.GradeMono
public import OAI.NumberTheory.Langlands.GradeSplit
public import OAI.NumberTheory.Langlands.RelA.Conveys
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.MixOps
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Crossing

/-!
# Comparing flags through a grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


variable [Measured C] [LengthComplete C] [Fintype ι] [LinearOrder ι]

namespace Grading

variable (G : Grading X Y ι) (H : Grading Z W ι)

theorem stableScore (F) : G.split.StableScore (G.rankMono.mapScore2 F) :=
  fun t => G.stable_grSub (F.ge t)

theorem ge_mapScore2 (F) (t) :
    (G.rankMono.mapScore2 F).ge t = G.grSub (F.ge t) := rfl

theorem inRange_mapScore2 {F : Score2 (Sb X)} {a b} (h : F.InRange a b) :
    (G.rankMono.mapScore2 F).InRange a b := by
  constructor
  · simpa using G.rankMono.monotone_mapScore h.1
  · simpa using G.rankMono.monotone_mapScore h.2

variable {G} {S : Split X κ} {T : Split Y κ}

theorem Blockwise.stableScore (h : G.Blockwise S T) {F} (hf : S.StableScore F) :
    T.StableScore (G.rankMono.mapScore2 F) := fun t => h.grSub (hf t)

theorem Blockwise.mixScore [Finite κ] (h : G.Blockwise S T)
    {F : κ → Score2 (Sb X)} (hf : ∀ i, S.StableScore (F i)) :
    G.rankMono.mapScore2 (S.mixScore F) = T.mixScore fun i => G.rankMono.mapScore2 (F i) := by
  ext t : 2
  rw [ge_mapScore2, Split.ge_mixScore, Split.ge_mixScore]
  exact h.mix (fun i => hf i t)

end Grading

namespace Split

variable {S : Split X ι}

theorem StableScore.grade {F} (h : S.StableScore F) :
    S.grading.rankMono.mapScore2 F = F := by
  ext t : 2
  exact (h t).grade

@[simp] theorem grade_score_iff (F) : S.grading.rankMono.mapScore2 F = F ↔ S.StableScore F :=
  ⟨fun h => h ▸ S.grading.stableScore _, StableScore.grade⟩

end Split

variable (G : Grading X Y ι) (H : Grading Z W ι)

theorem RelA.Conveys.grade {R : RelA X Z} {F F' δ} (h : R.Conveys F F' δ) :
    (G.grRel H R).Conveys (G.rankMono.mapScore2 F) (H.rankMono.mapScore2 F')
      ((G.grRel H R).defect (len C) + δ) := by
  constructor
  · intro t
    rw [Grading.ge_mapScore2, Grading.ge_mapScore2]
    refine (dist_triangle ..).trans (add_le_add ?_
      ((H.dist_grSub ..).trans (h.fwd t)))
    rw [dist_comm]
    exact G.dist_push ..
  · intro t
    rw [Grading.ge_mapScore2, Grading.ge_mapScore2, ← defect_flip,
      ← Grading.grRel_flip]
    refine (dist_triangle ..).trans (add_le_add ?_
      ((G.dist_grSub ..).trans (h.rev t)))
    rw [dist_comm]
    exact H.dist_push ..


theorem Grading.dist_sq_pushScore (R : RelA X Z) (F : Score (Sb X)) {B : ℝ} (hB : 0 ≤ B) :
    dist (H.rankMono.mapScore2 (R.pushScore B F))
      ((G.grRel H R).pushScore B (G.rankMono.mapScore F)) ^ 2 ≤
        8 * B ^ 2 * (G.grRel H R).defect (len C) := by
  refine Score.d2_sq_le_of_ge_rdist hB (RelA.defect_nonneg ..)
    (H.inRange_mapScore2 (R.inRange_pushScore F hB))
    (RelA.inRange_pushScore _ _ hB) ?_
  intro t hl hu
  rw [ge_mapScore2, RelA.ge_pushScore_of_mem _ _ hl hu, RelA.ge_pushScore_of_mem _ _ hl hu]
  exact G.dist_push H R (F.ge t)

end OAI.NumberTheory.Langlands
