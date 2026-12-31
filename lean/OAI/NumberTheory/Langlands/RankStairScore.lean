module

public import OAI.NumberTheory.Langlands.RankStair
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
public import OAI.NumberTheory.Langlands.ScoreSpace
public import OAI.NumberTheory.Langlands.Score.PiScore
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Grading scores by a staircase

Exactness for scores compatible with the staircase. Also the elementary gap criterion
`Score.ge_add_scale_of_gap`, useful to create compatible scores at small displacements
(Paper 8 tangent bins).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace RankStair

variable {n : ℕ} {c : RankStair n L}

/-- All score cuts compare with the staircase. -/
def Compatible (c : RankStair n L) (Y : Score L) : Prop :=
  ∀ t i, Y.ge t ≤ c i ∨ c i ≤ Y.ge t

variable {Y : Score L}

omit [Ranked L] [CutOK L] in
theorem compatible_of_ge (h : ∀ i, ∃ s, Y.ge s = c i) : c.Compatible Y := by
  intro t i
  obtain ⟨s, hs⟩ := h i
  rw [← hs]
  exact (le_total s t).imp (fun le => Y.ge_antitone le) fun le => Y.ge_antitone le

theorem Compatible.grade_inf (hy : c.Compatible Y) (D : Score L) (s t : ℝ) :
    c.grade (Y.ge s ⊓ D.ge t) = c.grade (Y.ge s) ⊓ c.grade (D.ge t) :=
  c.grade_inf (hy s) _

theorem Compatible.grade_add (hy : c.Compatible Y) (D : Score L) :
    c.grade.mapScore (Y + D) = c.grade.mapScore Y + c.grade.mapScore D :=
  c.grade.mapScore_add (hy.grade_inf D)

theorem Compatible.pairLaw_grade (hy : c.Compatible Y) (D : Score L) :
    (c.grade.mapScore Y).pairLaw (c.grade.mapScore D) = Y.pairLaw D :=
  (c.grade.pairLaw_mapScore (hy.grade_inf D)).trans (one_smul NNReal _)

theorem Compatible.pair_grade (hy : c.Compatible Y) (D : Score L) :
    (c.grade.mapScore Y).pair (c.grade.mapScore D) = Y.pair D := by
  rw [Score.pair, Score.pair, hy.pairLaw_grade]

theorem Compatible.d2_grade (hy : c.Compatible Y) (D : Score L) :
    (c.grade.mapScore Y).d2 (c.grade.mapScore D) = Y.d2 D := by
  rw [Score.d2, Score.d2, hy.pairLaw_grade]

theorem Compatible.grade_add₂ {Y : Score2 L} (hy : c.Compatible Y.toScore) (D : Score2 L) :
    c.grade.mapScore2 (Y + D) = c.grade.mapScore2 Y + c.grade.mapScore2 D :=
  Score2.toScore_injective (hy.grade_add D.toScore)

theorem Compatible.dist_grade {Y : Score2 L} (hy : c.Compatible Y.toScore) (D : Score2 L) :
    dist (c.grade.mapScore2 Y) (c.grade.mapScore2 D) = dist Y D :=
  hy.d2_grade D.toScore

theorem dist_grade_le (c : RankStair n L) (Y D : Score2 L) :
    dist (c.grade.mapScore2 Y) (c.grade.mapScore2 D) ≤ dist Y D := by
  simpa using c.grade.dist_le Y D

theorem coord_grade_inRange (i : Fin n) {a b : ℝ}
    (ha : c i.succ ≤ Y.ge a) (hb : Y.ge b ≤ c i.castSucc) :
    ((c.grade.mapScore Y).coord i).InRange a b := by
  constructor
  · apply (Score.ge_eq_top ..).mp
    refine RankIcc.ext ?_
    rw [Score.ge_coord, RankMono.ge_mapScore, grade_val, RankIcc.val_top, grCut,
      inf_eq_right.mpr ha, sup_eq_left.mpr (c.step i)]
  · apply (Score.gt_eq_bot ..).mp
    apply bot_unique
    refine le_trans (Score.gt_le_ge ..) (le_of_eq (RankIcc.ext ?_))
    rw [Score.ge_coord, RankMono.ge_mapScore, grade_val, RankIcc.val_bot, grCut,
      sup_eq_right.mpr (inf_le_left.trans hb)]

end RankStair

/-- Inside a score gap wide enough, a bounded displacement preserves the cut. -/
theorem Score.ge_add_scale_of_gap {Z D : Score L} {u : L} {B t x : ℝ}
    (ht : 0 < t) (hD : D.InRange (-B) B)
    (hz : Z.ge x = u) (hz' : Z.ge (x + 2 * B * t) = u) :
    (Z + D.scale t).ge (x + B * t) = u := by
  have hc (c : ℝ) : (constant (L := L) c).scale t = constant (c * t) := by
    ext s
    simp only [ge_scale _ ht, ge_constant, div_le_iff₀ ht]
  apply le_antisymm
  · have h := add_le_add_right (scale_mono hD.2 t) Z (x + B * t)
    rwa [hc, ← Z.addConst_eq_add, ge_addConst, add_sub_cancel_right, hz] at h
  · have h := add_le_add_right (scale_mono hD.1 t) Z (x + B * t)
    rwa [hc, ← Z.addConst_eq_add, ge_addConst,
      show x + B * t - -B * t = x + 2 * B * t by ring, hz'] at h

end OAI.NumberTheory.Langlands
