module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatConformalLaplacian
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators

/-!
# Squared-distance proxy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

/-- Discrete curvature parameter. -/
def curv : Kind → ℝ
  | .flat => 0
  | .hyp => 1

/-- Convenient proxy for squared distance. -/
def dial : Kind → ℝ → ℝ
  | .flat => fun r => r^2 / 4
  | .hyp => fun r => (Real.cosh r - 1) / 2

lemma radialScale_strict (k) : StrictMonoOn (dial k) (Ici 0) := by
  intro x hx y hy h
  cases k
  · exact div_lt_div_of_pos_right (pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)) (by norm_num)
  · exact div_lt_div_of_pos_right
      (by linarith only [Real.cosh_strictMonoOn hx hy h]) (by norm_num)

@[simp] lemma dial_zero (k) : dial k 0 = 0 := by cases k <;> simp [dial]
lemma dial_pos (k) {r} (hr : 0 < r) : 0 < dial k r :=
  dial_zero k ▸ radialScale_strict k self_mem_Ici hr.le hr

variable {k : Kind}

def gauge (q x : k.Plane) := dial k (dist q x)

lemma gauge_nonneg (q x : k.Plane) : 0 ≤ gauge q x :=
  (dial_zero k).ge.trans
    ((radialScale_strict k).monotoneOn self_mem_Ici dist_nonneg dist_nonneg)

@[simp] lemma gauge_self (q : k.Plane) : gauge q q = 0 := by simp [gauge]
lemma gauge_comm (q x : k.Plane) : gauge q x = gauge x q := congrArg _ (dist_comm ..)

namespace Dial

/-- Height is one or imaginary part. -/
def h (k : Kind) (z : ℂ) := (1-curv k) + curv k * z.im
def d (k : Kind) : ℂ →L[ℝ] ℝ := curv k • Complex.imCLM

lemma fder (k z) : HasFDerivAt (h k) (d k) z :=
  (d k).hasFDerivAt.const_add _

lemma smooth (k) : ContDiff ℝ 2 (h k) :=
  contDiff_const.add (d k).contDiff

variable (m : Face k)
open scoped UpperHalfPlane

lemma height (x) :
    0 < h k (m.ch x) ∧ k.factor x = (h k (m.ch x))⁻¹ := by
  rw [Face.ch,m.coe]
  cases k
  · simp [h,curv, Kind.factor]
  · change ℍ at x
    simpa [Kind.factor,h,curv,Kind.coord] using x.im_pos

lemma formula (q x) :
    gauge q x = (h k (m.ch q))⁻¹ * ((‖m.ch x - m.ch q‖ ^ 2 / 4) / h k (m.ch x)) := by
  rw [gauge, dist_comm, Face.ch, Face.ch, m.coe, m.coe]
  cases k
  · change ℂ at q x
    simp [h,curv,dial]
    exact congrArg (fun z : ℝ => z ^ 2) (dist_eq_norm x q)
  · change ℍ at q x
    simp only [dial,h,curv,Kind.coord,sub_self,one_mul,zero_add]
    change (Real.cosh (dist x q) - 1) / 2 = (q.im)⁻¹ * ((_ / _) / x.im)
    rw [UpperHalfPlane.cosh_dist, dist_eq_norm]
    ring

lemma both {z w} (hz : z ∈ m.c.source) (hw : w ∈ m.c.source) :
    ContDiffAt ℝ 2 (fun p : ℂ × ℂ => gauge (m.c p.1) (m.c p.2)) (z,w) := by
  have hp {u} (hu : u ∈ m.c.source) : h k u ≠ 0 :=
    m.chc hu ▸ (height m (m.c u)).1.ne'
  have t : ContDiffAt ℝ 2 (fun p : ℂ × ℂ =>
      (h k p.1)⁻¹ * ((‖p.2 - p.1‖ ^ 2 / 4) / h k p.2)) (z,w) :=
    (((smooth k).comp contDiff_fst).contDiffAt.inv (hp hz)).mul
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_fst)).contDiffAt.div_const 4 |>.div
        (((smooth k).comp contDiff_snd).contDiffAt) (hp hw))
  refine t.congr_of_eventuallyEq ?_
  filter_upwards [(m.c.open_source.prod m.c.open_source).mem_nhds ⟨hz,hw⟩] with p hp
  rw [formula m, m.chc hp.1, m.chc hp.2]

open InnerProductSpace
open scoped Laplacian

lemma norm_shift (b z : ℂ) : Δ (fun w => ‖w - b‖ ^ 2) z = 4 := by
  have h := Lap.norm_sq (z - b)
  rw [Lap.coord Complex.orthonormalBasisOneI] at h ⊢
  have e : fderiv ℝ (fun w => ‖w - b‖ ^ 2) =
      fun w => fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2) (w - b) :=
    funext fun _ => fderiv_comp_sub (f := fun w : ℂ => ‖w‖ ^ 2) b
  rw [e, fderiv_comp_sub, h]
  norm_num

lemma lap_height (k z) : Δ (h k) z = 0 := by
  rw [Lap.coord Complex.orthonormalBasisOneI,
    show fderiv ℝ (h k) = fun _ => d k from funext fun _ => (fder ..).fderiv]
  simp

lemma compute (k : Kind) {b z : ℂ} {a : ℝ} (hb : 4 * a * h k b = 1)
    (f : ℂ → ℝ) (hf : ContDiffAt ℝ 2 f z)
    (he : (fun w => h k w * f w) =ᶠ[𝓝 z] (fun w => a * ‖w - b‖ ^ 2)) :
    h k z ^ 2 * Δ f z = 1 + 2 * curv k * f z ∧
    h k z ^ 2 * ‖fderiv ℝ f z‖ ^ 2 = f z * (1 + curv k * f z) := by
  have lap : h k z * Δ f z + 2 * (curv k * fderiv ℝ f z Complex.I) = a * 4 := by
    have lhs := Lap.bilin Complex.orthonormalBasisOneI (ContinuousLinearMap.mul ℝ ℝ)
      (smooth k).contDiffAt hf
    simp [lap_height, (fder k z).fderiv, Fin.sum_univ_two, d] at lhs
    rw [← lhs, (laplacian_congr_nhds he).eq_of_nhds]
    have c : ContDiffAt ℝ 2 (fun w => ‖w - b‖ ^ 2) z :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact (laplacian_smul a c).trans (by rw [norm_shift]; rfl)
  have df := (fder k z).mul ((hf.differentiableAt (by decide)).hasFDerivAt)
  have de := (df.congr_of_eventuallyEq he.symm).unique
    (((hasFDerivAt_id z).sub_const b).norm_sq.const_mul a)
  have dx : h k z * fderiv ℝ f z 1 = a * (2 * (z-b).re) := by
    simpa [d,Complex.inner] using DFunLike.congr_fun de 1
  have dy : h k z * fderiv ℝ f z Complex.I =
      a * (2 * (z-b).im) - curv k * f z := by
    rw [eq_sub_iff_add_eq]
    rw [mul_comm (curv k)]
    simpa [d,Complex.inner] using DFunLike.congr_fun de Complex.I
  have hi : curv k * (z-b).im = h k z - h k b := by simp only [Complex.sub_im,h]; ring
  have id : curv k ^ 2 = curv k := by cases k <;> simp [curv]
  constructor
  · linear_combination
      h k z * lap - 2 * curv k * dy + hb - 4 * a * hi + 2 * f z * id
  · have hh : h k z * f z = a * ((z-b).re * (z-b).re + (z-b).im * (z-b).im) :=
      he.self_of_nhds.trans (by simp only [Complex.sq_norm, Complex.normSq_apply])
    rw [←dual_sq, mul_add, ←mul_pow, ←mul_pow, dx, dy]
    linear_combination -4*a * hh + f z * hb - 4*a*f z * hi + f z ^ 2 * id

end Dial

namespace Face
open Dial
variable (m : Face k)

lemma nice_gauge (q x) : m.Nice (gauge q) x := by
  have h := (both m (m.sch q) (m.sch x)).comp (m.ch x)
    (f := fun w => (m.ch q,w)) (by fun_prop)
  simpa only [Nice,Function.comp_def,cch] using h

lemma jets [Keel] (q x) :
    m.lap (gauge q) x = 1 + 2 * curv k * gauge q x ∧
    m.slope (gauge q) x = gauge q x * (1 + curv k * gauge q x) := by
  rw [lap, slope, m.w_eq (m.sch x), cch, (height m x).2, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
  have hb := (height m q).1.ne'
  have a : 4 * ((h k (m.ch q))⁻¹ / 4) * h k (m.ch q) = 1 := by field_simp
  rw [mul_comm _ (h k (m.ch x) ^ 2), mul_comm _ (h k (m.ch x) ^ 2)]
  have e : gauge q x = (gauge q ∘ m.c) (m.ch x) := by simp
  rw [e]
  apply compute _ a _ (m.nice_gauge q x)
  filter_upwards [m.c.open_source.mem_nhds (m.sch x)] with z hz
  have hp : h k z ≠ 0 := m.chc hz ▸ (height m (m.c z)).1.ne'
  rw [Function.comp_apply, formula m, m.chc hz]
  field_simp

end Face
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
