module

public import OAI.NumberTheory.Langlands.RankStairScore
public import OAI.NumberTheory.Langlands.Biscore.Biscore
import OAI.NumberTheory.Langlands.Biscore.BiscorePair

/-!
# Preserving opposition by staircase splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankStair

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ} (c : RankStair n L)

theorem grade_compl {x y : L} (hx : IsCompl x y)
    (hs : ∀ i, c i ⊓ x ⊔ c i ⊓ y = c i) :
    IsCompl (c.grade x) (c.grade y) := by
  have top : c.grade x ⊔ c.grade y = ⊤ := by
    refine funext fun i => RankIcc.ext ?_
    simp only [Pi.sup_apply, RankIcc.val_sup, Pi.top_apply, RankIcc.val_top, grade_val, grCut]
    rw [sup_sup_sup_comm, sup_idem, inf_comm x, inf_comm y, hs, sup_eq_left.mpr (c.step i)]
  have r := rk_sup_add_rk_inf (c.grade x) (c.grade y)
  rw [top, ← c.grade.map_top] at r
  rw [c.grade.rk_apply, c.grade.rk_apply, c.grade.rk_apply, grade_scale,
      one_mul, one_mul, one_mul, ← rk_sup_add_rk_inf x y,
      hx.sup_eq_top, hx.inf_eq_bot] at r
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr top⟩
  exact (eq_of_le_of_rk_ge bot_le (by simpa using (add_left_cancel r).le)).symm

theorem grade_opp (P : Biscore L) (hs : ∀ i, P.Splits (c i)) :
    c.grade.mapScore P.pos + c.grade.mapScore P.neg = 0 := by
  apply Biscore.opp_of_cuts
  intro t
  rw [RankMono.ge_mapScore, RankMono.gt_mapScore]
  exact c.grade_compl (P.isCompl t) (fun i => hs i t)

/-- The common-level criterion: each edge is top, bottom or a closed cut at Y. -/
theorem grade_opp₂ {Y D E : Score2 L} (hy : ∀ i, c i = ⊥ ∨ c i = ⊤ ∨ ∃ t, c i = Y.ge t)
    (h : D + E = 0) (he : D.pair Y + E.pair Y = 0) :
    c.grade.mapScore2 D + c.grade.mapScore2 E = 0 := by
  let P : Biscore L := ⟨D.toScore, E.toScore, congrArg Score2.toScore h⟩
  have hp : P.Respects Y.toScore := (Biscore.respects_iff_pair D.l2 E.l2 Y.l2).mpr he
  apply Score2.toScore_injective
  apply c.grade_opp P
  intro i
  rcases hy i with hb|ht|⟨t, ht⟩
  · rw [hb]; exact P.splits_bot
  · rw [ht]; exact P.splits_top
  · rw [ht]; exact hp t

end OAI.NumberTheory.Langlands.RankStair
