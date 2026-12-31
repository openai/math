module

public import OAI.NumberTheory.Langlands.Price.NoCap
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Liouville after reflection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Metric Set Filter Topology
open Complex (I)
open scoped ComplexConjugate

def Minor (f : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, (g z).re = f z ∧
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w ∧ (g w).re ≤ f w

lemma Minor.nocap {f : ℂ → ℝ} {z : ℂ} (m : Minor f z) : NoCap f z := by
  obtain ⟨g,e,h⟩ := m
  refine NoCap.of_disk _ h ?_
  intro r p sub b db s
  have a : ((g - b) z).re ≤ 0 := by
    refine disk_re p (DifferentiableOn.sub (fun _ hw => (sub hw).1.differentiableWithinAt) db) ?_
    intro w hw
    exact sub_nonpos.mpr ((sub (sphere_subset_closedBall hw)).2.trans (s w hw))
  exact e ▸ (sub_nonpos.mp a)

lemma Minor.comp {f : ℂ → ℝ} {z : ℂ} {k : ℂ → ℂ} (m : Minor f (k z))
    (dk : Differentiable ℂ k) : Minor (f ∘ k) z := by
  obtain ⟨g,e,h⟩ := m
  refine ⟨g ∘ k, e, ?_⟩
  filter_upwards [(dk z).continuousAt.eventually h] with w hw
  exact ⟨hw.1.comp _ (dk w),hw.2⟩

lemma liouville {f : ℂ → ℝ} (cf : Continuous f) (mf : ∀ z, Minor f z)
    {M : ℝ} (bd : ∀ z, f z ≤ M) (a d : ℂ) : f d ≤ f a := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  obtain ⟨r,p,sub⟩ := Metric.mem_nhds_iff.mp
    (cf.continuousAt.preimage_mem_nhds (Iio_mem_nhds hy))
  have t : Tendsto (fun x => ‖d-a‖ * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ‖d-a‖
  obtain ⟨x,hx⟩ := (t.eventually (gt_mem_nhds p)).exists
  let k (z : ℂ) := a + (d-a) * Complex.exp (x * (-I*z-1))
  have dk : Differentiable ℂ k := by unfold k; fun_prop
  have hi : k I = d := by simp [k]
  rw [← hi]
  refine NoCap.halfPlane rfl (cf.comp dk.continuous).continuousOn
    (fun _ _ => ((mf _).comp dk).nocap) (fun _ _ => bd _) Set.countable_empty
    (fun w _ Y hY => ?_) (z := I) (by simp)
  have kw : k w ∈ ball a r := by
    simpa [k,mem_ball,dist_eq_norm_sub,Complex.norm_exp] using hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((dk w).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds kw))]
    with z hz
  exact le_of_lt (lt_trans (sub hz) hY)

lemma reflected {f : ℂ → ℝ} (cf : ∀ z, 0 < z.im → ContinuousAt f z)
    (mf : ∀ z, 0 < z.im → Minor f z) {M : ℝ} (bd : ∀ z, 0 < z.im → f z ≤ M)
    (mono : ∀ z w : ℂ, 0 < z.im → z.re = w.re → z.im ≤ w.im → f z ≤ f w)
    {a d : ℂ} (ha : 0 < a.im) (hd : 0 < d.im) :
    f d ≤ f a := by
  let b := min a.im d.im
  have p : 0 < b := lt_min ha hd
  let r (z : ℂ) := z + 2*b*I
  let k (z : ℂ) := if b ≤ z.im then z else r (conj z)
  have ck : Continuous k := by
    refine Continuous.if_le continuous_id (by unfold r; fun_prop) continuous_const
      Complex.continuous_im (fun z h => ?_)
    apply Complex.ext <;> simp [r,h]
    ring
  have u (z : ℂ) : 0 < (k z).im := by
    unfold k; split
    · exact p.trans_le ‹_›
    · simp [r]; linarith
  rw [← show k a = a from ite_eq_left (min_le_left ..),
      ← show k d = d from ite_eq_left (min_le_right ..)]
  apply liouville (f := f ∘ k)
    (continuous_iff_continuousAt.mpr fun z => (cf _ (u z)).comp ck.continuousAt)
    _ (fun z => bd _ (u z))
  intro z
  by_cases h : b ≤ z.im
  · obtain ⟨g,e,l⟩ := mf z (p.trans_le h)
    refine ⟨g, by simpa [Function.comp,k,h], ?_⟩
    filter_upwards [l,Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (p.trans_le h))] with w hw wp
    refine ⟨hw.1, hw.2.trans ?_⟩
    change f w ≤ f (if b ≤ w.im then w else r (conj w))
    split
    · exact le_rfl
    · apply mono _ _ wp (by simp [r])
      simp [r]; linarith
  · have uz := u z
    rw [show k z = r (conj z) from ite_eq_right h] at uz
    obtain ⟨g,e,l⟩ := (mf _ uz).comp (k := r) (by unfold r; fun_prop)
    refine ⟨conj ∘ g ∘ conj, ?_, ?_⟩
    · simp [Function.comp,k,h]
      exact e
    filter_upwards [Complex.continuous_conj.continuousAt.eventually l,
      Complex.continuous_im.continuousAt.eventually (gt_mem_nhds (lt_of_not_ge h))]
      with w hw (wp : w.im < b)
    refine ⟨differentiableAt_conj_conj_iff.mpr hw.1, ?_⟩
    simpa [Function.comp,k,wp.not_ge] using hw.2

end OAI.NumberTheory.Langlands.Price.Highland
