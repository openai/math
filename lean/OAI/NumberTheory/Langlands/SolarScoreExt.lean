module

public import OAI.NumberTheory.Langlands.IsSolar
public import OAI.NumberTheory.Langlands.PrismStrip
public import OAI.NumberTheory.Langlands.Score2.ScoreBT
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.PrismPost
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Solar determinacy from indicators
-/

public section

namespace OAI.NumberTheory.Langlands

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {p : Y}

omit [CutOK L] in
private theorem prism_ext {R S : Prism L p}
    (h : ∀ w u, R.rect w u = S.rect w u) : R = S := by
  cases R; cases S
  have m := funext fun w => funext (h w)
  cases m
  rfl

theorem RankMono.solar_score (r : RankMono L M) (hr : r.scale = 1) :
    IsSolar 0 0 r.mapScore2 where
  norm x := by
    rw [← dist_eq_d₂, ← dist_eq_d₂]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change (r.mapScore x.toScore).d2 0 ^ 2 = x.toScore.d2 0 ^ 2
    rw [Score.d2_zero_sq, Score.d2_zero_sq, r.pair_self, hr, one_mul]
  map_shift x t := by
    rw [Score2.shift_eq, Score2.shift_eq, RankMono.mapScore2_addConst]
  monotone := fun _ _ h => r.monotone_mapScore h

/-- Two solar maps (one obtained from a prism) agree provided that they agree on indicators.
Here one of the maps may read scores through any specialization of levels by a monotone,
rank-preserving cut map. -/
theorem Prism.Sends.eq_map_of_ind
    {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X} {R : Prism L o}
    {f : X → Y} {g : Score2 M → Y}
    (hf : IsSolar o p f) (hg : IsSolar 0 p g) (r : RankMono L M) (hr : r.scale = 1)
    (h : ∀ u : L, ∀ w : PosReal,
      f (R.rect w u).val.val = g ((Score2.ind (r u)).scale w))
    (x : Score2 L) {y : X} (hx : R.Sends x.toScore y) :
    f y = g (r.mapScore2 x) := by
  have c := Score2.isScoreChart (L := L)
  have d := hg.comp (r.solar_score hr)
  have e : R.post hf = c.prism.post d := by
    refine prism_ext (fun w u => BTWin.ext ?_)
    rw [Prism.rect_post, Prism.rect_post,
      IsSolar.val_val_win, IsSolar.val_val_win]
    have a : (c.prism.rect w u).val.val = (Score2.ind u).scale w :=
      Score2.toScore_injective (c.map_rect w u)
    rw [a, Function.comp_apply, RankMono.mapScore2_scale, RankMono.mapScore2_ind, h]
  have k := hx.post hf
  rw [e] at k
  exact k.unique ((c.sandwich x).post d).sends

theorem Prism.map_send_score
    {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
    [MetricSpace X] [BTMetric X] [CompleteSpace X]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
    (R : Prism L o) (S : Prism M p) {f : X → Y}
    (hf : IsSolar o p f) (r : RankMono L M) (hr : r.scale = 1)
    (h : ∀ w u, f (R.rect w u).val.val = (S.rect w (r u)).val.val)
    (F : Score2 L) :
    f (R.send F.toScore) = S.send (r.mapScore2 F).toScore := by
  have := BTMetric.rankCC X
  refine (R.sends F.l2).eq_map_of_ind hf S.isSolar r hr ?_ F
  intro u w
  rw [h, ← S.strip_zero]
  exact (S.sends_scale_ind (r u) w.2).send_eq.symm

end OAI.NumberTheory.Langlands
