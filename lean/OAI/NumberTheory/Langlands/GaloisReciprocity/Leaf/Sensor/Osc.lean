module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor.Tree
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
Integration in thresholds in the leaf estimate. Control the evaluation-wise
choice uniformly in the threshold using the oscillation of the rank profile
(which is invariant under changes of gates).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor

open MeasureTheory.Langlands

open _root_.MeasureTheory Tiles Angular Set Shutter


variable {A : Alphabet}

private theorem dist_osc {D : Rack} (y z : D.Flag A)
    (he : ∀ t, rk (z.ge t) = rk (y.ge t)) {U d : ℝ} (hu : y.d1 z ≤ U) (hd : 0 < d) (t : ℝ) :
    rdist (z.ge t) (y.ge t) ≤ U / d + 2 * (rk (y.ge t) - rk (y.ge (t+d))) := by
  rw [rdist_comm, ← sub_le_iff_le_add, le_div_iff₀ hd]
  let b := rdist (y.ge t) (z.ge t) - 2 * (rk (y.ge t) - rk (y.ge (t+d)))
  have hb : b * d = ∫ _ in Ioc t (t+d), b := by simp [hd.le, mul_comm]
  rw [hb]
  rw [Score.d1_eq_integral] at hu
  have hi := Score.integrable_rdist_ge y.l2.l1 z.l2.l1
  refine le_trans ?_ hu
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc t (t+d)) hi
    (.of_forall fun _ => rdist_nonneg ..))
  refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Ioc ?_
  intro u hu
  dsimp only [b]
  have h := rdist_triangle (y.ge t) (y.ge u) (z.ge t)
  have h' := rdist_triangle (y.ge u) (z.ge u) (z.ge t)
  rw [rdist_comm _ (y.ge u), rdist_of_le (y.ge_antitone hu.1.le)] at h
  rw [rdist_of_le (z.ge_antitone hu.1.le), he, he] at h'
  linarith only [h, h', rk_mono (y.ge_antitone hu.2)]

private theorem osc_int {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) (f : ℝ → ℝ)
    (h : Antitone f) (h₀ : ∀ t, 0 ≤ f t) (h₁ : ∀ t, f t ≤ 1) :
    IntegrableOn (fun t => f t - f (t+d)) (Ioc a b) ∧
    (∫ t in Ioc a b, f t - f (t+d)) ≤ d := by
  have hf {a b} : IntervalIntegrable f volume a b := h.intervalIntegrable
  have hg : IntervalIntegrable (fun t => f (t+d)) volume a b :=
    Antitone.intervalIntegrable (fun _ _ hx => h (add_le_add_left hx _))
  refine ⟨(hf.sub hg).1, ?_⟩
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_interval_sub_interval_comm hf hf hf]
  refine (sub_le_self _ (intervalIntegral.integral_nonneg (le_add_of_nonneg_right hd)
    (fun t _ => h₀ t))).trans ?_
  exact (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd) hf intervalIntegrable_const
    (fun t _ => h₁ t)).trans (by simp)

variable {K : Sky} {S : Static} {F : Surface K S} {X : Shape K}
    {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s : Sensor F X μ} {a : Stamps K ι} {L : ℝ} {n : ℕ} {C : ℝ}

public theorem Tree.pay_toll {R U P : ℝ}
    (h : s.Tree a Finset.univ n C) (hs : s.Responds L) (hL : 0 ≤ L) (hf : F.SlotLaw)
    (hr : X.Regular) (hu : ∀ v, ((a.part v).shape X).Regular)
    (x : (F.slot X).Flag A) (g : ι → Equiv.Perm A)
    (hx : x.InRange (-R) R) (hR : 0 ≤ R) (hU : 0 ≤ U) (hP : 0 < P)
    (he : ∀ e, ∃ (px : Pixel X) (w : px.pane → Equiv.Perm A), Zones.ByOrbit px (s.walk e) ∧
      ((a.pixel X).rotate g x).d1 (px.rotate w x) ≤ U) :
    (F.fee X).toll R ((a.pixel X).rotate g x) ≤
      (F.fee X).toll R x + ↑(2 * (R*C + n * L * (P*U + R/P)) : ℝ) := by
  let y := (a.pixel X).rotate g x
  have hx' := (F.fee X).toll_accrues hx
  have hy' := (F.fee X).toll_accrues (show y.InRange (-R) R from
    (a.pixel X).rotate_inRange hf g x hx)
  rcases hR.eq_or_lt with rfl|hR
  · refine le_trans (hy'.mono_ae hx' (by simp [Filter.EventuallyLE])) ?_
    apply le_add_of_nonneg_right
    apply EReal.coe_nonneg.mpr
    simp only [zero_mul, zero_div, add_zero, zero_add]
    positivity
  let d := R/P
  have hd : 0 < d := div_pos hR hP
  let osc (t : ℝ) := rk (y.ge t) - rk (y.ge (t+d))
  have hi : IntegrableOn osc (Ioc (-R) R) ∧ (∫ t in Ioc (-R) R, osc t) ≤ d :=
    osc_int (by linarith only [hR]) hd.le (fun t => rk (y.ge t))
      (fun _ _ ht => rk_mono (y.ge_antitone ht))
      (fun _ => rk_nonneg _) (fun _ => (F.slot X).rk_le_one _)
  have hj : Integrable (fun t => U/d + 2 * osc t) (volume.restrict (Ioc (-R) R)) :=
    (integrable_const _).add (hi.1.const_mul _)
  have hk : Integrable (fun t => C + n * L * (U/d + 2 * osc t)) (volume.restrict (Ioc (-R) R)) :=
    (integrable_const _).add (hj.const_mul _)
  refine le_trans (hy'.mono (hx'.add (Accrues.coe hk)) ?_) ?_
  · intro t
    apply h.pay_cut hs hL hf hr hu x g t
    intro e
    obtain ⟨px,w,ho,hc⟩ := he e
    exact ⟨_, (fun p q => hs.orbit hf ho p q w x t),
      dist_osc y _ (fun t => (rk_rot hf _ _ _ t).trans (rk_rot hf _ _ _ t).symm) hc hd t⟩
  refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
  rw [integral_add (integrable_const _) (hj.const_mul _), integral_const_mul,
    integral_add (integrable_const _) (hi.1.const_mul _), integral_const_mul]
  simp only [setIntegral_const, Real.volume_real_Ioc, sub_neg_eq_add,
    max_eq_left (show 0 ≤ R+R by positivity), smul_eq_mul]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi.2 (by norm_num))) (by positivity)))
  apply le_of_eq
  dsimp [d]
  field_simp
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor
