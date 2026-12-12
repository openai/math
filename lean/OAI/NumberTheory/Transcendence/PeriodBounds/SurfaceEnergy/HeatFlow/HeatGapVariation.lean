module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPlaneEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatPositiveTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.DirichletIntegral
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.WeakCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators

/-!
# First variation of signed-gap energy
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open InnerProductSpace
open scoped Laplacian

namespace EmbeddingLaw

@[expose] def part (v : ℂ) (φ : ℂ → ℝ) (z : ℂ) := fderiv ℝ φ z v

lemma lap {φ : ℂ → ℝ} {z} (hf : ContDiffAt ℝ 2 φ z) :
    Δ φ z = part 1 (part 1 φ) z + part Complex.I (part Complex.I φ) z := by
  have hd := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h (v : ℂ) : part v (part v φ) z = fderiv ℝ (fderiv ℝ φ) z v v := by
    unfold part
    rw [show (fun x => fderiv ℝ φ x v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ φ) from rfl,
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, h]

variable {U K : Set ℂ} {r d : ℂ → ℝ}

lemma p_diff (hr : ContDiff ℝ 2 r) (v : ℂ) : ContDiff ℝ 1 (part v r) :=
  (hr.fderiv_right le_rfl).clm_apply contDiff_const

@[expose] def field (v : ℂ) (d r : ℂ → ℝ) :=
  (d * d * (1 - 2 * r)) * part v r

lemma prod_lip {d' : ℂ → ℝ} (h : LocallyLipschitzOn U d) (h' : LocallyLipschitzOn U d') :
    LocallyLipschitzOn U (d * d') := by
  have m : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
  rw [locallyLipschitzOn_iff_restrict]
  exact m.locallyLipschitz.comp (h.restrict.prodMk h'.restrict)

lemma coef (hr : Torch K r) : ContDiff ℝ 2 (1 - 2 * r) :=
  contDiff_const.sub (contDiff_const.mul hr.diff)

lemma coef_lip (hr : Torch K r) : LocallyLipschitzOn U (1 - 2 * r) :=
  ((coef hr).of_le (by decide)).locallyLipschitz.locallyLipschitzOn

lemma nil [WeakCalculus.Scalar] (hm : Mat U K) (hd : LocallyLipschitzOn U d) (hr : Torch K r) (v : ℂ) :
    IntegrableOn (part v (field v d r)) K ∧ (∫ z in K, part v (field v d r) z) = 0 := by
  have s : tsupport (part v r) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ v).trans (hr.supp hm.cp)
  have p : WeakCalculus.Probe (part v r) U :=
    ⟨p_diff hr.diff v,hm.cp.of_isClosed_subset (isClosed_tsupport _) s,s.trans hm.sub⟩
  have hs : WeakCalculus.Stays (field v d r) :=
    (WeakCalculus.Scalar.fine hm.op (prod_lip (prod_lip hd hd) (coef_lip hr))).stays hm.op p
  refine ⟨(hs.rough.integrable_d hs.compact v).integrableOn,
    (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans (hs.integral v)⟩
  intro z hz
  exact image_eq_zero_of_notMem_tsupport (fun h => hz (s (tsupport_mul_subset_right
    ((tsupport_fderiv_apply_subset ℝ v) h))))

lemma part_mul {f g : ℂ → ℝ} {z} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (v : ℂ) : part v (f*g) z = f z * part v g z + g z * part v f z := by
  simp [part, fderiv_mul hf hg]

lemma part_coef (hr : Torch K r) (z v : ℂ) :
    part v (1 - 2 * r) z = -2 * part v r z := by
  have h := hr.diff.differentiable (by decide) z
  change fderiv ℝ ((fun _ => (1:ℝ)) - ((fun _ => (2:ℝ)) * r)) z v = _
  rw [fderiv_sub (by fun_prop) (by fun_prop), fderiv_mul (by fun_prop) h]
  simp [part]

lemma one_side (hr : Torch K r) (z v : ℂ) (h : r z ≤ 1) (hd : DifferentiableAt ℝ d z) :
    part v ((1 - 2 * r) * d) z ^ 2 / 2 - part v d z ^ 2 / 2 ≤
      d z ^ 2 * ((1 - 2 * r z) * part v (part v r) z) - part v (field v d r) z := by
  have hr' := (coef hr).differentiable (by decide) z
  have hp := (p_diff hr.diff v).differentiable one_ne_zero z
  rw [field, part_mul hr' hd, part_mul ((hd.mul hd).mul hr') hp, part_mul (hd.mul hd) hr',
    part_mul hd hd, part_coef hr]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.ofNat_apply]
  have h' : 0 ≤ r z * (1 - r z) * part v d z ^ 2 :=
    mul_nonneg (mul_nonneg (hr.nonneg z) (sub_nonneg.mpr h)) (sq_nonneg _)
  linear_combination 2 * h'

/-- Integration by parts in the pair estimate. -/
lemma release [WeakCalculus.Scalar] (alg : MetricVelocity.Foundations.{0,0})
    (hm : Mat U K) (hd : LocallyLipschitzOn U d)
    (hr : Torch K r) (h : ∀ z, r z ≤ 1) :
    energy 1 ((1 - 2 * r) * d) K - energy 1 d K ≤
      ∫ z in K, d z ^ 2 * ((1 - 2 * r z) * Δ r z) := by
  let b z := d z ^ 2 * ((1 - 2 * r z) * Δ r z)
  let p v := part v (field v d r)
  have hi : IntegrableOn b K :=
    ((hd.continuousOn.mono hm.sub).pow 2 |>.mul
      (((coef hr).continuous.mul hr.lap_cont).continuousOn)).integrableOn_compact hm.cp
  have n (v) : IntegrableOn (p v) K ∧ (∫ z in K, p v z) = 0 := nil hm hd hr v
  have e : (∫ z in K, b z) = ∫ z in K, b z - (p 1 z + p Complex.I z) := by
    have s : IntegrableOn (fun z => p 1 z + p Complex.I z) K :=
      (n _).1.integrable.add (n _).1
    rw [integral_sub hi s, integral_add (n _).1 (n _).1,
      (n _).2, (n _).2, add_zero, sub_zero]
  have hf := prod_lip (coef_lip hr) hd
  have f := hm.dir_int alg hf
  have g := hm.dir_int alg hd
  change _ ≤ ∫ z in K, b z
  unfold energy
  rw [← integral_sub f g, e]
  refine integral_mono_ae (f.integrable.sub g)
    (hi.integrable.sub ((n _).1.integrable.add (n _).1)) ?_
  filter_upwards [hm.dir_ae alg hf, hm.dir_ae alg hd] with z hz dz
  dsimp only [b, p]
  rw [hz.2, dz.2, ← dual_sq, ← dual_sq, lap hr.diff.contDiffAt]
  have a := one_side hr z 1 (h z) dz.1
  have c := one_side hr z Complex.I (h z) dz.1
  unfold part at a c ⊢
  linear_combination a + c

end EmbeddingLaw
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
