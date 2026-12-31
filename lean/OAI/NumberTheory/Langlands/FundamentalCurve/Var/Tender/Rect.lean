module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Neutral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Tensor
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Quota
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery

/-!
# Hardy rectangles

For hard nozzles, relaxed limiting degree is additive on rectangles (we state
it in finite-degree cases).
Lower bound direct by recovery. For the upper bound,
charge the left/right nozzles toward the two desired target cuts and
the product toward both cylinders; apply quota.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac NNReal
open ArithmeticIntersections Arith Spindle Filter _root_.Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}
  {a : Nozzle D X} {b : Nozzle D Y}

lemma wrap_tensor (s : Seeds X) (u : Seeds Y) :
    wrap (X ⊗ₒ Y) (fun i => (s i).tensor (u i)) = (wrap X s).tensor (wrap Y u) :=
  (rawPlan U R).sub_tensor (Dye X) (Dye Y) s u

variable [NozzleAPI] [U.CI]

private lemma lim_pen (ha : Hard a) (s : Seeds X) (r : ℝ≥0) (t : ℝ) :
    Tendsto (fun i =>
      ((purse X i).degree.penalize (s i) r).capacity (a.cut i) (a.c i + t)) U.f
      (𝓝 ((a.degree.penalize (wrap X s) r).capacity ⊤ t)) := by
  simpa only [pay, CutTilt.refMap_cons, CutTilt.refMap_nil, Degree.add_charges_penalize,
    CutTilt.charges_nil, add_zero] using
    ha.settles.tendsto_pay [(r,s)] (fun x => x) (tendsto_const_nhds (x := t))

private lemma pen_zero (ha : Hard a) (s : Seeds X) (r : ℝ≥0) :
    Tendsto (fun i =>
      ((purse X i).degree.penalize (s i) r).capacity (a.cut i) (a.c i)) U.f
      (𝓝 0) := by
  have h := lim_pen ha s r 0
  have l : (a.degree.penalize (wrap X s) r).capacity ⊤ 0 = 0 := by
    refine le_antisymm (Degree.capacity_le _ fun k _ => ?_) (Degree.capacity_nonneg ..)
    rw [Degree.reward, Degree.penalize_apply, zero_mul, EReal.coe_zero, add_zero]
    refine (add_le_add (ha.nonpos k) ?_).trans_eq (add_zero 0)
    rw [EReal.coe_nonpos, neg_nonpos]
    exact mul_nonneg r.coe_nonneg (gap_nonneg ..)
  simpa only [l,add_zero] using h

private lemma lim_pen₂ (ha : Hard a) (s u : Seeds X) (r : ℝ≥0) (t : ℝ) :
    Tendsto (fun i =>
      (((purse X i).degree.penalize (s i) r).penalize (u i) r).capacity
        (a.cut i) (a.c i + t)) U.f
      (𝓝 (((a.degree.penalize (wrap X s) r).penalize (wrap X u) r).capacity ⊤ t)) := by
  simpa only [pay, CutTilt.refMap_cons, CutTilt.refMap_nil, Degree.add_charges_penalize,
    CutTilt.charges_nil, add_zero] using
    ha.settles.tendsto_pay [(r,u),(r,s)] (fun x => x) (tendsto_const_nhds (x := t))

variable [ChargeTensorAPI]

lemma Hard.capacity_rect (ha : Hard a) (hb : Hard b)
    (s : Sb (Dye X)) (u : Sb (Dye Y)) {t} (ht : 0 < t) :
    (a.tensor b).degree.capacity (s.tensor u) t ≤
      a.degree.capacity s t / t * b.degree.capacity u t := by
  obtain ⟨s,rfl⟩ := (rawPlan U R).sub_surjective _ s
  obtain ⟨u,rfl⟩ := (rawPlan U R).sub_surjective _ u
  refine ge_of_tendsto (((a.degree.tendsto_capacity_penalize_top _ _).div_const t).mul
    (b.degree.tendsto_capacity_penalize_top _ _)) (.of_forall fun r => ?_)
  let l : Seeds (X ⊗ₒ Y) := fun i => (s i).tensor ⊤
  let k : Seeds (X ⊗ₒ Y) := fun i => (⊤ : Sb _).tensor (u i)
  have hl : (wrap X s).tensor (wrap Y u) ≤ wrap _ l := by
    rw [← wrap_tensor]
    exact (rawPlan U R).sub_mono _ fun _ => Sb.tensor_mono le_rfl le_top
  have hk : (wrap X s).tensor (wrap Y u) ≤ wrap _ k := by
    rw [← wrap_tensor]
    exact (rawPlan U R).sub_mono _ fun _ => Sb.tensor_mono le_top le_rfl
  change (a.tensor b).degree.capacity ((wrap X s).tensor (wrap Y u)) t ≤ _
  rw [← Degree.capacity_penalize_of_le _ hl r, ← Degree.capacity_penalize_of_le _ hk r]
  have h := ((((lim_pen ha s r t).div_const t).mul (lim_pen hb u r t)).add
    ((rank_wrap Y (fun _ => ⊤)).mul (pen_zero ha s r))).add (ha.full.mul (pen_zero hb u r))
  rw [mul_zero, add_zero, mul_zero, add_zero] at h
  refine (Degree.capacity_mono _ le_top _).trans (le_of_tendsto_of_tendsto
    (lim_pen₂ (ha.tensor hb) l k r t) h (.of_forall fun i => ?_))
  dsimp only [l,k]
  rw [cut_tensor, Sb.tensor_top, Sb.top_tensor, Sb.tensor_eq_inf]
  exact quota ((((purse X i).pairTensorLaw (purse Y i)).penalty_left _ r).swap.penalty_left
    _ r).swap _ _ _ _ ht

omit [NozzleAPI] [U.CI] in
lemma score_rect (a : Nozzle D X) (b : Nozzle D Y) (i : I) (s u) :
    (a.tensor b).score i (s.tensor u) =
      a.score i s * ↑(rk u) + b.score i u * ↑(rk s) := by
  rw [score_eq, score_eq a, score_eq b,
      Degree.reward, Degree.reward, Degree.reward,
      Bundle.degree_apply, Bundle.degree_apply, Bundle.degree_apply, Sb.rk_tensor]
  erw [(purse X i).d_tensor_all (purse Y i)]
  rw [EReal.right_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (rk_nonneg u)) (EReal.coe_ne_top _),
      EReal.right_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (rk_nonneg s)) (EReal.coe_ne_top _),
      add_add_add_comm (_ * (rk u : EReal)) (↑(_ * rk s) * _) _ _,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
  congr 2
  dsimp only [Nozzle.tensor]
  ring

lemma Hard.degree_rect (ha : Hard a) (hb : Hard b)
    {s : Sb (Dye X)} {u : Sb (Dye Y)} {v w : ℝ}
    (hs : a.degree s = v) (hu : b.degree u = w) :
    (a.tensor b).degree (s.tensor u) = ((v * rk u + w * rk s : ℝ) : EReal) := by
  apply le_antisymm
  · have h₁ := EReal.tendsto_coe.mp (hs ▸ a.degree.tendsto_capacity_sub s)
    have h₂ := EReal.tendsto_coe.mp (hu ▸ b.degree.tendsto_capacity_sub u)
    have h := (((h₁.mul_const (rk u)).add (h₂.mul_const (rk s))).add
      ((h₁.mul h₂).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))))
    rw [mul_zero,add_zero] at h
    refine le_of_tendsto_of_tendsto ((a.tensor b).degree.tendsto_capacity_sub _) (EReal.tendsto_coe.mpr h) ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Sb.rk_tensor, EReal.coe_le_coe_iff]
    refine (sub_le_sub (ha.capacity_rect hb s u ht) le_rfl).trans_eq ?_
    field_simp; ring
  · obtain ⟨r,hr,rfl,g⟩ := ha.settles.recover s
    obtain ⟨p,hp,rfl,k⟩ := hb.settles.recover u
    rw [hs] at g
    rw [hu] at k
    rw [← wrap_tensor]
    apply (ha.tensor hb).settles.score_le
    · filter_upwards [hr,hp] with i hi hj
      rw [cut_tensor]
      exact Sb.tensor_mono hi hj
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    simp only [score_rect]
    refine (EReal.continuousAt_add (p := (_,_)) ?_ ?_).tendsto.comp (Tendsto.prodMk_nhds
      (EReal.Tendsto.mul g (EReal.tendsto_coe.mpr (rank_wrap _ p)) ?_ ?_ ?_ ?_)
      (EReal.Tendsto.mul k (EReal.tendsto_coe.mpr (rank_wrap _ r)) ?_ ?_ ?_ ?_))
    all_goals simp [← EReal.coe_mul]

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
