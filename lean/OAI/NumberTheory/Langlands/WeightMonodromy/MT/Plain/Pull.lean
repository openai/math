module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Metric
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Scalar
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Pulling ordinary windows

The key is a right triangle. Put p = source-zero × target. Braid
ensures source × target is above both p and its shear. Bend computes
the distance between p and its shear; the right angle means the join
is source × target, a strict pull.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open ArithmeticGeometry.Langlands

open EN Analysis.Langlands.Square Thread _root_.Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


private lemma sub_mask {I} (hf : Mask f I) {k} (hk : 0 ≤ k) :
    Mask (f - (1/2:ℝ) • fade k f) I := by
  have hm := (hf.toFrame.fade hk).meas
  refine hf.of_le (hf.meas.sub (hm.const_smul _)) ?_ (.of_forall fun x =>
    sub_le_self _ (mul_nonneg (by norm_num) (fade_nonneg ..)))
  exact (hf.fade_le hk).mono fun x h => sub_nonneg.mpr
    ((mul_le_of_le_one_left (fade_nonneg k f x) (by norm_num : (1/2:ℝ) ≤ 1)).trans h)

variable [PictureAPI] [EmMetricTheorem]
variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r

public lemma pulls {j} {A : Sample p n} {D : Sample p j}
    (w : A →+ D)
    (hf : Fit D f) {k} (hk : 0 ≤ k) (hg : Fit A (fade k f))
    {I} (ha : Narrow A.width I) (hb : Narrow D.width I) (hi : InBand f I)
    {d} (hd : EnergyLE f d)
    {c : Whole p} (hc : ‖c‖ = Real.exp (-k))
    (h : ∀ x a, ‖D.lift (a + w x) - D.lift a - c * A.lift x‖ ≤ Real.exp (-d)) :
    Pulls (window C A (fade k f)) (window C D f) w := by
  have mf : Mask f I := ⟨hf.toFrame,hi⟩
  have mg : Mask (fade k f) I := ⟨hg.toFrame,hi.weaken hg.nonneg (hf.fade_le hk)⟩
  have ray := RayAPI.sensor r C
  refine pulls_of_distance (C := labOf D) w (nonneg C r hg) ?_ ?_
  · rw [Sees, state C r hf,state C r hg,← warm_zero (C.ray ..)]
    refine ray.braid _ _ _ (A.slot r) (D.slot r) ha hb mf mg hd hk c hc (fun _ => h) le_rfl
      (.of_forall fun x => ?_)
    rw [add_zero]
    exact sub_le_iff_le_add.mp (le_max_left ..)
  · dsimp only
    have mid {X : L} (p q : State G X) : dist p q ^ 2 = 4 * dist p (interp p q (1/2)) ^ 2 := by
      rw [dist_comm p (interp ..),dist_interp_left _ _ (by norm_num) (by norm_num)]
      ring
    have v := hg.scale (show (1/2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    have dz := dist_zero C r v
    rw [← Em.dist_state,state C r v, Em.state_zero] at dz
    rw [show dist (window C A (fade k f)).state 0 ^ 2 = _ from dist_zero C r hg,
      mid,state C r hf,
      ray.bend _ _ _ (A.slot r) (D.slot r) ha hb mf hd hk c hc (fun _ => h),dist_tens_sq,
      dist_comm 0,dz,ray_distance_zero C _ (D.slot r) hb mf (sub_mask mf hk)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_sub_cancel, mul_pow,
      integral_const_mul]
    ring

public lemma pulls_margin {j} (h : j ≤ n) (A : Sample p n) (D : Sample p j)
    (w : A →+ D) (c : Whole p)
    (hw : ∀ x, D.embed (w x) = Ball.proj p j c * Ball.reduce p h (A.embed x))
    {d} (hd : Depth p c d) :
    ∃ a, depthBudget p j ≤ a ∧ 0 < a ∧
      ∀ f, Fit D f → Fit A f → EnergyLE f a →
        Pulls (window C A (spend .base p d f)) (window C D f) w := by
  let z (y : A × D) := D.lift (y.2 + w y.1) - D.lift y.2 - c * A.lift y.1
  have hz y : Ball.proj p j (z y) = 0 := by
    dsimp only [z]
    rw [map_sub,map_sub,map_mul,D.proj_lift,D.proj_lift,map_add,add_sub_cancel_left,
      hw,← A.proj_lift,Ball.reduce_proj,sub_self]
  obtain ⟨_,h₁,h₂,h₃⟩ := margin_exists z hz
  refine ⟨_,h₁,h₂,fun f hf hg he => ?_⟩
  obtain ⟨_,hn,hb⟩ := hf.narrow
  obtain ⟨_,hn',hb'⟩ := hg.narrow
  have e : ‖c‖ = Real.exp (-(d * Real.log p)) := by
    rw [hd.norm_eq,← neg_mul, ← log_pRad, Real.exp_log (pRad_pos p d)]
  have hk : 0 ≤ d * Real.log p :=
    neg_nonpos.mp (Real.exp_le_one_iff.mp (e ▸ show ‖c‖ ≤ 1 from c.prop))
  exact pulls C r w hf hk (hg.fade hk) (hn'.subset Set.inter_subset_right)
    (hn.subset Set.inter_subset_left) (hb.inter hb') he e (fun x a => h₃ (x,a))

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain
