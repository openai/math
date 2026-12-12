module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.Shared.Laplacian

/-!
# Coordinates and Laplacian
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

/-- Coordinates on the whole plane. -/
structure Face (k : Kind) where
  g : ConformalMetric k.Plane
  fits : Fits k id g
  c : Tile k.Plane
  tar : c.target = univ
  coe : ∀ x, c.symm x = k.coord x

open scoped Laplacian

namespace Face

lemma exists_face [Keel] [QuotientMetricLaws] (k : Kind) : Nonempty (Face k) :=
  let ⟨_,hg⟩ := Keel.plane_gown k
  let ⟨_,ht,he⟩ := QuotientMetricLaws.coord k
  ⟨⟨_,hg,_,ht,he⟩⟩

variable {k : Kind} (m : Face k) {z : ℂ}

def ch := fun x => m.c.symm x

lemma tch (x) : x ∈ m.c.target := by rw [m.tar]; trivial
lemma sch (x) : m.ch x ∈ m.c.source := m.c.map_target (m.tch x)
@[simp] lemma cch (x) : m.c (m.ch x) = x := m.c.right_inv (m.tch x)
lemma chc (hz : z ∈ m.c.source) : m.ch (m.c z) = z := m.c.left_inv hz

lemma continuous : Continuous m.ch :=
  continuous_iff_continuousAt.mpr fun x => m.c.symm.continuousAt (m.tch x)

def w (z) := m.g.stretch m.c z ^ 2

lemma w_pos (hz : z ∈ m.c.source) : 0 < m.w z := pow_pos (m.g.pos m.c hz) _
lemma w_cont : ContinuousOn m.w m.c.source := (m.g.smooth m.c).continuousOn.pow 2

lemma w_eq [Keel] (hz : z ∈ m.c.source) : m.w z = k.factor (m.c z) ^ 2 := by
  have e : k.coord ∘ m.c =ᶠ[𝓝 z] id :=
    (m.c.open_source.eventually_mem hz).mono fun _ h =>
      ((m.coe _).symm.trans (m.chc h))
  rw [w, Keel.stretch m.fits m.c hz, e.deriv_eq]
  simp

def lap (f : k.Plane → ℝ) (x : k.Plane) :=
  Δ (f ∘ m.c) (m.ch x) / m.w (m.ch x)

def slope (f : k.Plane → ℝ) (x : k.Plane) :=
  ‖fderiv ℝ (f ∘ m.c) (m.ch x)‖ ^ 2 / m.w (m.ch x)

def Nice (f : k.Plane → ℝ) (x : k.Plane) := ContDiffAt ℝ 2 (f ∘ m.c) (m.ch x)

lemma nice_const (r : ℝ) (x) : m.Nice (fun _ => r) x := contDiffAt_const
lemma lap_const (r : ℝ) (x) : m.lap (fun _ => r) x = 0 := by simp [lap, Function.comp_def]

variable {m : Face k} {x : k.Plane} {f h : k.Plane → ℝ}

lemma Nice.cont (hf : m.Nice f x) : ContinuousAt f x := by
  simpa only [Function.comp_def, cch] using hf.continuousAt.comp m.continuous.continuousAt

lemma Nice.sub (hf : m.Nice f x) (hh : m.Nice h x) : m.Nice (f - h) x := ContDiffAt.sub hf hh

lemma lap_sub (hf : m.Nice f x) (hh : m.Nice h x) :
    m.lap (f - h) x = m.lap f x - m.lap h x := by
  rw [lap, lap, lap, ← sub_div]
  exact congrArg (· / _) (hf.laplacian_sub hh)

lemma lap_nonpos (hf : m.Nice f x) (h : IsLocalMax f x) : m.lap f x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (Lap.nonpos ((show IsLocalMax f (m.c (m.ch x)) from by simpa).comp_continuous
      (m.c.continuousAt (m.sch x))) hf) (m.w_pos (m.sch x)).le

lemma lap_comp (hf : m.Nice f x) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x)) :
    m.Nice (φ ∘ f) x ∧
    m.lap (φ ∘ f) x =
      m.lap f x * deriv φ (f x) + m.slope f x * deriv (deriv φ) (f x) := by
  have c : ContDiffAt ℝ 2 φ ((f ∘ m.c) (m.ch x)) := by simpa
  refine ⟨c.comp _ hf, ?_⟩
  rw [lap,lap,slope,Function.comp_assoc,Lap.scalar_comp c hf]
  simp only [Function.comp_apply, cch, smul_eq_mul]
  ring

lemma slope_comp (hf : m.Nice f x) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x)) :
    m.slope (φ ∘ f) x = deriv φ (f x) ^ 2 * m.slope f x := by
  have h : fderiv ℝ ((φ ∘ f) ∘ m.c) (m.ch x) =
      deriv φ (f x) • fderiv ℝ (f ∘ m.c) (m.ch x) := by
    rw [Function.comp_assoc, fderiv_comp _
        (by simpa using hφ.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
      Function.comp_apply, cch]
    ext v
    rw [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
    simp [mul_comm]
  rw [slope,slope,h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_div_assoc]

lemma Nice.add (hf : m.Nice f x) (hh : m.Nice h x) : m.Nice (f + h) x := ContDiffAt.add hf hh

lemma lap_add (hf : m.Nice f x) (hh : m.Nice h x) :
    m.lap (f + h) x = m.lap f x + m.lap h x := by
  rw [lap, lap, lap, ← add_div]
  exact congrArg (· / _) (hf.laplacian_add hh)

lemma Nice.smul (hf : m.Nice f x) (r : ℝ) : m.Nice (r • f) x := ContDiffAt.smul contDiffAt_const hf

lemma lap_smul (hf : m.Nice f x) (r : ℝ) :
    m.lap (r • f) x = r * m.lap f x := by
  rw [lap, lap, ← mul_div_assoc]
  exact congrArg (· / _) (InnerProductSpace.laplacian_smul r hf)

end Face
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
