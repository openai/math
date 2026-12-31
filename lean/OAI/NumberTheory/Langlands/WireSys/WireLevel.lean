module

public import OAI.NumberTheory.Langlands.WireSys.WireRepetition
public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Quiet flags and semiflat levels

If a quiet flag has independent levels across two copies, those levels
are semiflat. We use repetition again, on the centered indicator of a
level. Although we don't know these repetitions' laws a priori, we can
maintain the invariant that testing against levels on fresh wires
gives nonnegative pairings. This forces equality by testing against
the quiet flag itself. Hence the norm estimates.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Complete]
  {X Y Z : C}


private theorem cross_constant (x : S.Silk X) (b : ℝ) (Y : C) :
    S.cross x (.constant b : S.Silk Y) = x.mean * (S.mass Y * b) := by
  have e : S.sndF X (.constant b : S.Silk Y) = .constant b :=
    Score2.toScore_injective (RankHom.mapScore_constant ..)
  rw [cross, e, Score2.toScore_constant, Score.pair_constant, S.mean_fstF]
  ring

theorem cross_addConst (x : S.Silk X) (y : S.Silk Y) (b : ℝ) :
    S.cross x (y.addConst b) = S.cross x y + x.mean * (S.mass Y * b) := by
  have low (z : S.Silk Y) (a) :
      S.cross x z + x.mean * (S.mass Y * a) ≤ S.cross x (z.addConst a) := by
    rw [show z.addConst a = z + .constant a from
      Score2.toScore_injective (Score.addConst_eq_add ..), ← S.cross_constant]
    exact S.cross_add ..
  have e : (y.addConst b).addConst (-b) = y :=
    Score2.toScore_injective ((Score.addConst_addConst ..).trans
      (by rw [add_neg_cancel, Score.addConst_zero]))
  have := low (y.addConst b) (-b)
  rw [e, mul_neg, mul_neg, ← sub_eq_add_neg, sub_le_iff_le_add] at this
  exact this.antisymm (low ..)

private noncomputable def ci (p : S.pred X) : S.Silk X :=
  (Score2.ind p).addConst (-(rk p / S.mass X))

private theorem cross_ci (y : S.Silk Y) (p : S.pred X) (m : 0 < S.mass X) :
    S.cross y (ci S p) = S.cross y (.ind p) - y.mean * rk p := by
  rw [ci, cross_addConst, mul_neg, mul_div_cancel₀ _ m.ne', mul_neg]
  rfl

private theorem ind_cross_ci (q : S.pred Y) (p : S.pred X) (m : 0 < S.mass X) :
    S.cross (.ind q) (ci S p) = S.discrepancy q p := by
  rw [cross_ci _ _ _ m, cross_ind, Score2.toScore_ind, Score.mean_ind]; rfl

private theorem mean_ci (p : S.pred X) (m : 0 < S.mass X) : (ci S p).mean = 0 := by
  rw [ci, Score2.toScore_addConst, Score.addConst_eq_add,
    Score.mean_add (Score2.l2 _).l1 (Score.bounded_constant _).l2.l1,
    Score2.toScore_ind, Score.mean_ind, Score.mean_constant]
  rw [S.rk_top, mul_neg, mul_div_cancel₀ _ m.ne', add_neg_cancel]

open MeasureTheory Filter _root_.Topology

private theorem layer_zero {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (x y : Score2 L) (hz : x.mean = 0) (h : x.pair y ≤ 0)
    (hn : ∀ s, 0 ≤ x.pair (.ind (y.ge s))) (t : ℝ) :
    x.pair (.ind (y.ge t)) = 0 := by
  let := Ranked.metricSpace L
  obtain ⟨i,e⟩ := x.l2.pair_by_layer y.l2
  unfold Score.pairLayer at i e
  simp only [hz, ite_self, sub_zero] at i e
  rw [e] at h
  have hae := (integral_eq_zero_iff_of_nonneg hn i).mp (h.antisymm (integral_nonneg hn))
  refine le_antisymm ?_ (hn t)
  by_contra! pos
  have ht := ((Score.uniformContinuous_pair_ind x.l2.l1).continuous.tendsto _).comp
    (y.tendsto_ge_left t)
  obtain ⟨a,ha,h⟩ := (nhdsLT_basis t).mem_iff.mp (ht.eventually (lt_mem_nhds pos))
  have : 0 < volume (Set.Ioo a t) := by simp [ha]
  refine this.ne' (measure_mono_null ?_ (ae_iff.mp hae))
  exact fun s hs => (show 0 < x.pair (.ind (y.ge s)) from h hs).ne'

private theorem semiflat_ci (p : S.pred X)
    (h : 0 < S.mass X → S.Quiet (ci S p)) : S.Semiflat p := by
  intro Y q
  rcases (S.mass_nonneg X).eq_or_lt with z|m
  · rw [discrepancy, sub_nonpos]
    refine (S.rk_le_mass _).trans ?_
    rw [mass_tensor, ← z, mul_zero]
    exact mul_nonneg (S.rk_nonneg _) (S.rk_nonneg _)
  · rw [← ind_cross_ci _ _ _ m]
    exact h m _ _

variable {S}

/-- Independent levels of a quiet flag are semiflat. -/
theorem Quiet.semiflat_ge {z : S.Silk Z} (h : S.Quiet z)
    (hi : ∀ s t, S.discrepancy (z.ge s) (z.ge t) = 0) (t : ℝ) :
    S.Semiflat (z.ge t) := by
  apply semiflat_ci
  intro m
  let w := ci S (z.ge t)
  have mw : w.mean = 0 := mean_ci S _ m
  have pw (s : ℝ) : 0 ≤ S.cross (.ind (z.ge s)) w :=
    ((ind_cross_ci S _ _ m).trans (hi s t)).ge
  let P {X} (x : S.Silk X) (a : ℝ) :=
    x.pair x = a ∧ x.mean = 0 ∧ ∀ s, 0 ≤ S.cross (.ind (z.ge s)) x
  refine S.quiet_repeat P (fun _ _ p => p.1.le) w _ ⟨rfl,mw,pw⟩ m ?_
  rintro X x _ ⟨rfl,mx,px⟩
  have wx : S.cross x w = 0 := by
    dsimp only [w]
    rw [cross_ci _ _ _ m, mx, zero_mul, sub_zero, cross, sndF_ind, Score2.toScore_ind]
    refine layer_zero (S.fstF _ x) (S.sndF _ z)
      (by rw [mean_fstF, mx, mul_zero]) (h _ x) ?_ t
    intro s
    have := px s
    rwa [cross_comm, cross, sndF_ind] at this
  refine .inr ⟨_, .refl _, ?_⟩
  rw [slide_refl]
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [norm_blend, wx, mul_zero, add_zero]
  · rw [mean_blend, mw, mx, mul_zero, mul_zero, add_zero]
  · exact le_trans (add_nonneg (mul_nonneg m.le (px s))
      (mul_nonneg (S.mass_nonneg _) (pw s))) (S.cross_blend ..)

/-- Every cut from an independent system is semiflat. -/
theorem Emb.semiflat {T : WireSys C} [T.Complete] [S.Independent]
    (e : S.Emb T) (p : S.pred X) : T.Semiflat (e p) := by
  apply semiflat_ci
  rw [← e.mass_eq]
  intro m
  have eq : e.pushF (ci S p) = ci T (e p) := by
    unfold ci
    apply Score2.toScore_injective
    rw [pushF, RankHom.toScore_mapScore2, Score2.toScore_addConst, Score2.toScore_addConst,
      RankHom.mapScore_addConst, Score2.toScore_ind, RankHom.mapScore_ind, e.mass_eq, e.rk_app]
    rfl
  rw [← eq]
  exact e.quiet (mean_ci S _ m) m

end OAI.NumberTheory.Langlands.WireSys
