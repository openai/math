module

public import OAI.NumberTheory.Langlands.Recording.Layers.LayersIntertwine
public import OAI.NumberTheory.Langlands.ArrayScore
public import OAI.NumberTheory.Langlands.ScoreSpace

import OAI.NumberTheory.Langlands.Recording.Grading.GradingLaw
import OAI.NumberTheory.Langlands.RankMonoHom
import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw

public section

namespace OAI.NumberTheory.Langlands.Recording.Layers.Valid
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {L : Type} [LinearOrder L] [Fintype L] {X : C}
  {P : Layers X L} {I : Type*} [Finite I]
  {F : Score (Sb X)}

/-- Grading contracts amplified displacement for any isomorphism
supported on the array. -/
lemma array_displacement (h : P.Valid) (hf : F.L2)
    {g : IsoA (copies I X) (copies I X)}
    {b : ∀ l, IsoA (copies I (P.obj l)) (copies I (P.obj l))}
    (hcomp : ∀ j i, P.Compatible P (bipro.entry g.hom j i)
      (fun l => bipro.entry (b l).hom j i)) :
    ∑ l, ((P.score l F).diag I).d2 ((b l).score ((P.score l F).diag I)) ^ 2 ≤
      (F.diag I).d2 (g.score (F.diag I)) ^ 2 := by
  let Q := sum (fun _ : I => P)
  have v : Q.Valid := valid_sum _ (fun _ => h)
  have hd : (F.diag I).L2 := (copies.rankHom I X).toRankMono.l2_mapScore hf
  have hg : (g.score (F.diag I)).L2 := g.rankHom.toRankMono.l2_mapScore hd

  have hc : Q.Compatible Q g.hom (fun l => (b l).hom) :=
    compatible_sum hcomp
  have he (l) : Q.score l (F.diag I) = (P.score l F).diag I := by
    refine Score.ext (funext fun t => ?_)
    erw [v.ge_score, Score.ge_diag, Score.ge_diag, h.ge_score]
    exact sum_cut _ _ _
  have := v.grading.sum_d2_sq hd hg
  simp only [← hc.intertwine v v, he, one_mul] at this
  exact this

end OAI.NumberTheory.Langlands.Recording.Layers.Valid
