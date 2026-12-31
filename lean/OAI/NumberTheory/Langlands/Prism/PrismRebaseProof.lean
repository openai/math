module

public import OAI.NumberTheory.Langlands.Prism.PrismRebase
public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismPost
import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Rebasing existence

Transfer along ideal endpoints: from p, the ray for each score must
have the same ideal endpoint as the original ray from o. The new
endpoint map (specialize along that ray at time 1) is solar since
it is a pointwise limit of finite interpolations; this supplies
the rebased prism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Langlands

open _root_.Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X]
    {L : Type*} [CompleteLattice L] [Ranked L] {o p q : X}
    [MetricSpace X] [BTMetric X] [CompleteSpace X] [CutOK L]

attribute [local instance] BTMetric.rankCC BT.cat

section

variable (R : Prism L o) {F : Score L}

def rayEnd (F : Score L) := titsEnd fun t => R.send (F.scale t)

lemma ray_rayEnd (hf : F.L2) {t} (ht : 0 ≤ t) :
    (R.rayEnd F).ray o t = R.send (F.scale t) := by
  have hr : IsGeoRay (fun t => R.send (F.scale t)) := 
    R.isGeoRay (F := F) fun t _ => R.sends (hf.scale t)
  have hz : R.send (F.scale 0) = o := by simpa [Score.scale_zero] using R.isSolar.base
  simpa only [rayEnd,hz] using hr.titsEnd_ray ht

lemma rayEnd_unit (hf : F.L2) : (R.rayEnd F).ray o 1 = R.send F := by
  simpa [Score.scale_one] using R.ray_rayEnd hf zero_le_one

private lemma interp_tendsto (p : X) (hf : F.L2) :
    Tendsto (fun t => interp p (R.send (F.scale t)) (1/t)) atTop
      (𝓝 ((R.rayEnd F).ray p 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_const_nhds.div_atTop
    tendsto_id : Tendsto (fun t : ℝ => dist o p / t) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h := zero_lt_one.trans_le ht
  rw [← R.ray_rayEnd hf h.le, ← (R.rayEnd F).interp_ray_div p zero_le_one ht]
  refine (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one h).mpr ht)).trans ?_
  rw [dist_self, mul_zero, zero_add, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((R.rayEnd F).ray_dist_le ..) h.le

private lemma solar_rayEnd (p : X) :
    IsSolar (0 : Score2 L) p (fun F => (R.rayEnd F.toScore).ray p 1) where
  norm F := by
    rw [← R.isSolar.norm F, ← R.rayEnd_unit F.l2,
      ← dist_eq_d₂, ← dist_eq_d₂, Tits.dist_ray_base _ _ zero_le_one,
      Tits.dist_ray_base _ _ zero_le_one]
  monotone := by
    intro F G h
    have := BTMetric.orderClosedTopology X
    apply le_of_tendsto_of_tendsto' (R.interp_tendsto p F.l2) (R.interp_tendsto p G.l2)
    intro t
    exact BT.interp_mono le_rfl
      (R.isSolar.monotone (show F.scale t ≤ G.scale t from Score.scale_mono h t)) _
  map_shift F a := by
    refine tendsto_nhds_unique (R.interp_tendsto p (shift F a).l2)
      ((((BTMetric.isometry_shift a).continuous.tendsto _).comp (R.interp_tendsto p F.l2)).congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h := zero_lt_one.trans_le ht
    have e : (shift F a).toScore.scale t = (shift (F.scale t) (t*a)).toScore := by
      rw [Score2.shift_eq, Score2.shift_eq, Score2.toScore_addConst,
        Score2.toScore_addConst, Score2.toScore_scale]
      ext s
      rw [Score.ge_scale _ h, Score.ge_addConst, Score.ge_addConst, Score.ge_scale _ h,
        sub_div, mul_div_cancel_left₀ _ h.ne']
    rw [e, R.isSolar.map_shift]
    simpa [Function.comp, ← mul_assoc, h.ne'] using
      (BT.interp_shift_shift p (R.send (F.scale t)) (by positivity) ((div_le_one h).mpr ht) 0 (t*a)).symm

end

lemma exists_rebase (R : Prism L o) (p : X) : ∃ S : Prism L p, R.Rebases S := by
  let h := R.solar_rayEnd p
  let S := Score2.isScoreChart.prism.post h
  refine ⟨S, fun F hf => ?_⟩
  have hs : S.Sends F ((R.rayEnd F).ray p 1) :=
    ((Score2.isScoreChart.sandwich ⟨F,hf⟩).post h).sends
  rw [hs.send_eq, ← R.rayEnd_unit hf, ← dist_eq_d₂, ← dist_eq_d₂]
  exact (R.rayEnd F).ray_dist_le ..

def rebase (R : Prism L o) (p : X) := (R.exists_rebase p).choose

lemma rebases_rebase (R : Prism L o) (p : X) : R.Rebases (R.rebase p) :=
  (R.exists_rebase p).choose_spec

variable {R : Prism L o} {S : Prism L p} {T : Prism L q} {F : Score L}

lemma Rebases.rayEnd (h : R.Rebases S) (hf : F.L2) :
    R.rayEnd F = S.rayEnd F := by
  refine Tits.unique_asymptotic o p (squeeze_zero' ?_ ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => dist o p / t) atTop (𝓝 0)))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    positivity
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [R.ray_rayEnd hf ht,S.ray_rayEnd hf ht,dist_eq_d₂,dist_eq_d₂]
  exact div_le_div_of_nonneg_right (h (hf.scale t)) ht

lemma Rebases.trans (h : R.Rebases S) (g : S.Rebases T) : R.Rebases T := by
  intro F hf
  rw [← R.rayEnd_unit hf, ← T.rayEnd_unit hf, h.rayEnd hf,g.rayEnd hf,
    ← dist_eq_d₂, ← dist_eq_d₂]
  exact Tits.ray_dist_le ..

lemma Rebases.strip_zero (h : R.Rebases S) (w : PosReal) (u : L) :
    dist (R.strip 0 w u) (S.strip 0 w u) ≤ dist o p := by
  rw [← (R.sends_scale_ind u w.prop).send_eq, ← (S.sends_scale_ind u w.prop).send_eq,
    dist_eq_d₂, dist_eq_d₂]
  exact h (R.sends_scale_ind u w.prop).l2

lemma Rebases.eq {S : Prism L o} (h : R.Rebases S) : R = S := by
  have hh : R.rect = S.rect := by
    funext w u
    apply BTWin.ext
    rw [← R.strip_zero, ← S.strip_zero]
    simpa using h.strip_zero w u
  cases R
  cases S
  cases hh
  rfl

lemma Rebases.unique {S' : Prism L p} (h : R.Rebases S) (h' : R.Rebases S') :
    S = S' :=
  (h.symm.trans h').eq

lemma Rebases.rebase_eq (h : R.Rebases S) : R.rebase p = S :=
  (R.rebases_rebase p).unique h

@[simp] lemma rebase_self (R : Prism L o) : R.rebase o = R :=
  R.rebases_self.rebase_eq

@[simp] lemma rebase_rebase (R : Prism L o) (p q : X) : (R.rebase p).rebase q = R.rebase q :=
  ((R.rebases_rebase p).symm.trans (R.rebases_rebase q)).rebase_eq

lemma Rebases.asymptotic (h : R.Rebases S) (hf : F.L2) {f : ℝ → X} (hr : IsGeoRay f)
    (hp : f 0 = p) (C : ℝ)
    (bound : ∀ t, 0 ≤ t → dist (f t) (R.send (F.scale t)) ≤ C) :
    S.send F = f 1 := by
  rw [← S.rayEnd_unit hf, ← h.rayEnd hf]
  subst p
  exact (hr.asymptotic_bounded (R.rayEnd F) o C
    (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [R.ray_rayEnd hf ht]
      exact bound t ht) zero_le_one).symm

lemma rayEnd_speed (R : Prism L o) (hf : F.L2) : dist (R.rayEnd F) 0 = F.d2 0 := by
  rw [← one_mul (dist _ _), ← Tits.dist_ray_base _ o zero_le_one,
    R.rayEnd_unit hf, dist_eq_d₂, (R.sends hf).d₂_base]

lemma J_eq_neg_busemann (R : Prism L o) (hf : F.L2) (z : X) :
    R.J F z = -(R.rayEnd F).busemann o z := by
  apply Tendsto.limUnder_eq
  refine ((R.rayEnd F).tendsto_Q o z).neg.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Tits.Q, R.ray_rayEnd hf ht, R.rayEnd_speed hf, dist_comm z, dist_eq_d₂,
    ← neg_div, neg_sub]

lemma Rebases.J (h : R.Rebases S) (hf : F.L2) (z : X) :
    S.J F z = R.J F z - R.J F p := by
  rw [S.J_eq_neg_busemann hf, R.J_eq_neg_busemann hf, R.J_eq_neg_busemann hf,
    h.rayEnd hf]
  linarith only [(S.rayEnd F).busemann_add o p z]

lemma continuous_J_right (R : Prism L o) (hf : F.L2) : Continuous (R.J F) := by
  rw [funext (R.J_eq_neg_busemann hf)]
  exact continuous_iff_continuousAt.mpr fun _ =>
    (tendsto_const_nhds.busemann tendsto_const_nhds tendsto_id).neg

lemma Rebases.tendsto_interp (h : R.Rebases S) (hf : F.L2) :
    Tendsto (fun t => interp p (R.send (F.scale t)) (1/t)) atTop (𝓝 (S.send F)) := by
  rw [← S.rayEnd_unit hf, ← h.rayEnd hf]
  exact R.interp_tendsto p hf

end OAI.NumberTheory.Langlands.Prism
