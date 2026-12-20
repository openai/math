module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Labels
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open CompactlySupported CompactlySupportedContinuousMap Filter MeasureTheory Topology
open scoped ENNReal

variable {f g : Label}

lemma PL.cont (h : PL f) : Continuous f := by
  induction h with
  | aff => fun_prop
  | sup _ _ i j => exact i.max j
  | inf _ _ i j => exact i.min j

structure HasMean {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  val : ∫ x, f x ∂μ = a

namespace HasMean
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {a b : ℝ}

lemma add (h : HasMean μ f a) (k : HasMean μ g b) :
    HasMean μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.1 k.1,h.val,k.val]⟩
lemma sub (h : HasMean μ f a) (k : HasMean μ g b) :
    HasMean μ (fun x => f x - g x) (a-b) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.1 k.1,h.val,k.val]⟩

lemma nonneg (h : HasMean μ f a) (hf : ∀ x, 0 ≤ f x) : 0 ≤ a :=
  h.val ▸ integral_nonneg hf

lemma monotone_limit {g : ℕ → X → ℝ} {b : ℕ → ℝ}
    (h : ∀ n, HasMean μ (g n) (b n))
    (nn : ∀ n x, 0 ≤ g n x)
    (mono : Monotone g) (meas : Measurable f)
    (lim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (blim : Tendsto b atTop (𝓝 a)) : HasMean μ f a := by
  have L : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ENNReal.ofReal a := by
    apply tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (h n).integrable.aemeasurable.ennreal_ofReal)
      (.of_forall fun x _ _ h => ENNReal.ofReal_le_ofReal (mono h x))
      (.of_forall fun x => ENNReal.tendsto_ofReal (lim x)))
    refine (ENNReal.tendsto_ofReal blim).congr (fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (.of_forall (nn n)),(h n).2]
  have hn : 0 ≤ᵐ[μ] f := .of_forall fun x =>
    ge_of_tendsto' (lim x) (fun n => nn n x)
  refine ⟨⟨meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr
    (by rw [L]; simp)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn meas.aestronglyMeasurable, L]

  exact ENNReal.toReal_ofReal (ge_of_tendsto' blim fun n => (h n).nonneg (nn n))
end HasMean

lemma PL.normed : PL (fun z => ‖z‖) := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using PL.first.absolute.sup PL.second.absolute

namespace Plane
variable {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P)

lemma compact_of_outside (R : ℝ) (h : ∀ z, R < ‖z‖ → f z = 0) :
    HasCompactSupport f := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 R) (fun z hz => ?_)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun g => hz (h z g))

lemma exists_majorant (F : C_c(Phase, ℝ)) :
    ∃ G : C_c(Phase, ℝ), PL G ∧ 0 ≤ G + F := by
  have K : IsCompact (tsupport F) := F.hasCompactSupport
  obtain ⟨B,hB⟩ := (K.image (continuous_norm.sub F.continuous)).bddAbove
  let h := ((PL.const B).sub PL.normed).sup (PL.const 0)
  refine ⟨⟨⟨_,h.cont⟩,?_⟩,h,?_⟩
  · exact compact_of_outside B (fun z hz => max_eq_right (sub_nonpos.mpr hz.le))
  · intro z
    change 0 ≤ max (B-‖z‖) 0 + F z
    rw [← neg_le_iff_add_nonneg]
    by_cases hz : F z = 0
    · rw [hz,neg_zero]; exact le_max_right ..
    · refine le_max_of_le_left ?_
      have p : ‖z‖ - F z ≤ B := hB ⟨z, subset_closure hz, rfl⟩
      linarith

lemma tr_nn (h : PL f) (nn : 0 ≤ f) : 0 ≤ tr (A.render f) := by
  simpa using tr_mono (A.mono (PL.const 0) h nn)

private lemma exists_functional :
    ∃ Λ : C_c(Phase, ℝ) →ₚ[ℝ] ℝ, ∀ F : C_c(Phase, ℝ), PL F → Λ F = tr (A.render F) := by
  let p : C_c(Phase, ℝ) →ₗ.[ℝ] ℝ := {
    domain := {
      carrier := {F | PL F}
      add_mem' := fun h k => PL.add h k
      zero_mem' := PL.const 0
      smul_mem' := fun c _ h => PL.scale h c }
    toFun := {
      toFun := fun F => tr (A.render F.val)
      map_add' := fun F G => A.tr_add F.prop G.prop
      map_smul' := fun c F => A.tr_scale F.prop c } }
  let : PosSMulMono ℝ C_c(Phase, ℝ) :=
    ⟨fun _ hr _ _ h z => mul_le_mul_of_nonneg_left (h z) hr⟩
  obtain ⟨Λ, eqn, pos⟩ := riesz_extension (.positive _ _) p
    (fun F nn => A.tr_nn F.prop nn)
    (fun F => by
      obtain ⟨G,h,k⟩ := exists_majorant F
      exact ⟨⟨G,h⟩,k⟩)
  exact ⟨.mk₀ Λ pos, fun F h => eqn ⟨F,h⟩⟩

@[no_expose] def law : Measure Phase :=
  RealRMK.rieszMeasure A.exists_functional.choose

lemma mean_compact (h : PL f) (k : HasCompactSupport f) :
    HasMean A.law f (tr (A.render f)) := by
  unfold law
  let F : C_c(Phase, ℝ) := ⟨⟨_,h.cont⟩,k⟩
  exact ⟨h.cont.integrable_of_hasCompactSupport k,
    (RealRMK.integral_rieszMeasure _ F).trans (A.exists_functional.choose_spec F h)⟩

lemma tail_limit (x y : P) :
    Tendsto (fun n : ℕ => D (shift x (-n) ⊔ y) y) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun ε h => .of_forall (fun _ => h.trans_le (D_nn ..)),?_⟩
  intro ε h
  obtain ⟨T,hT⟩ := D_tail x y (ε/2) (half_pos h)
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)).mono
    (fun _ k => (hT _ k).trans_lt (half_lt_self h))

lemma mean_nonneg (h : PL f) (nn : ∀ z, 0 ≤ f z) :
    HasMean A.law f (tr (A.render f)) := by
  let g (n : ℕ) (z : Phase) := min (f z) (max (n-‖z‖) 0)
  have p (n) : PL (g n) := h.inf (((PL.const _).sub PL.normed).sup (PL.const 0))
  refine HasMean.monotone_limit (fun n => A.mean_compact (p n) ?_) ?_ ?_
    h.cont.measurable ?_ ?_
  · apply compact_of_outside (↑n)
    intro z hz
    unfold g
    rw [max_eq_right (sub_nonpos.mpr hz.le), min_eq_right (nn z)]
  · intro n z; exact le_min (nn z) (le_max_right ..)
  · intro i j hij z
    exact min_le_min le_rfl (max_le_max (sub_le_sub_right (Nat.cast_le.mpr hij) _) le_rfl)
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (f z + ‖z‖))] with n hn
    exact (min_eq_left (le_max_of_le_left (le_sub_iff_add_le.mpr hn))).symm
  · have q := h.add PL.normed
    let x := A.render (fun z => f z + ‖z‖)
    have l := (tail_limit x 0).sqrt.const_sub (tr (A.render f))
    rw [Real.sqrt_zero, sub_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => ?_)
      (fun n => tr_mono (A.mono (p n) h (fun _ => min_le_left ..)))

    rw [sub_le_comm, ← A.tr_sub h (p n)]
    refine le_trans (tr_mono (A.mono (h.sub (p n)) ((q.add (PL.const (-n))).sup (PL.const 0))
      (fun z => ?_))) ?_
    · unfold g
      rw [sub_le_comm]
      refine le_min (sub_le_self _ (le_max_right ..)) ?_
      linarith only [le_max_left (n-‖z‖) 0,le_max_left (f z + ‖z‖ + -n) 0]
    · rw [A.render_sup (q.add (PL.const _)) (PL.const _), A.render_shift q,A.render_zero]
      apply Real.le_sqrt_of_sq_le
      simpa using tr_sq_le (shift x (-n) ⊔ 0) 0

theorem mean (h : PL f) : HasMean A.law f (tr (A.render f)) := by
  have nn z := abs_nonneg (f z)
  have g := A.mean_nonneg (h.add h.absolute)
    (fun z => neg_le_iff_add_nonneg'.mp (neg_le_abs (f z)))
  rw [A.tr_add h h.absolute] at g
  simpa using g.sub (A.mean_nonneg h.absolute nn)

instance : IsProbabilityMeasure A.law := by
  have m := A.mean (PL.const 1)
  have w := ofReal_integral_eq_lintegral_ofReal m.1 (.of_forall fun _ => zero_le_one)
  rw [m.val,A.render_const,tr_shift] at w
  exact ⟨by simpa using w.symm⟩

end Plane
end OAI.NumberTheory.RankCircuits.Velo
