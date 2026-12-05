module

public import OAI.Yamabe.Monopole.QuaternionBasic
public import OAI.Yamabe.Manifolds.MatrixLogarithm
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import OAI.Yamabe.Manifolds.LieData.Construction
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
# Exponential on Sp(1), in imaginary quaternion coordinates
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole

open scoped Quaternion Topology
open Manifolds Filter

namespace Sp1

theorem norm_exp_quat (q : ℍ) :
    ‖NormedSpace.exp q‖ = Real.exp q.re := by
  rw [Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le]

def exp (v : ImaginaryQuaternion) : Sp1 :=
  mk (NormedSpace.exp (ImaginaryQuaternion.quat v)) (by rw [norm_exp_quat]; simp)

theorem coe_exp (v : ImaginaryQuaternion) :
    (exp v : ℍ) = NormedSpace.exp (ImaginaryQuaternion.quat v) := rfl

@[simp] theorem exp_zero : exp 0 = 1 := ext (by simp [coe_exp])

theorem continuous_exp : Continuous exp := by
  apply isometry_coe.isEmbedding.continuous_iff.mpr
  exact (ExpLog.contDiff_exp ⊤).continuous.comp ImaginaryQuaternion.quat.continuous

theorem exp_add_smul (s t : ℝ) (v : ImaginaryQuaternion) :
    exp ((s+t) • v) = exp (s • v) * exp (t • v) := by
  apply ext
  rw [coe_exp, coe_mul, coe_exp, coe_exp, add_smul, map_add, map_smul, map_smul]
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

/-- Local inverse of `exp` near the identity. -/
def log (g : Sp1) : ImaginaryQuaternion := ImaginaryQuaternion.im (ExpLog.log (g : ℍ))

theorem log_exp : ∀ᶠ v in 𝓝 (0 : ImaginaryQuaternion), log (exp v) = v := by
  have h : Tendsto ImaginaryQuaternion.quat (𝓝 (0 : ImaginaryQuaternion)) (𝓝 (0 : ℍ)) := by
    simpa using ImaginaryQuaternion.quat.continuous.tendsto 0
  filter_upwards [h.eventually ExpLog.log_exp] with v hv
  rw [log, coe_exp, hv, ImaginaryQuaternion.im_quat]

theorem log_one : log 1 = 0 := by simp [log]

theorem exp_log : ∀ᶠ g in 𝓝 (1 : Sp1), exp (log g) = g := by
  filter_upwards [(continuous_coe.tendsto 1).eventually ExpLog.exp_log] with g hg
  have hr : (ExpLog.log (g : ℍ)).re = 0 := by
    apply Real.exp_injective
    rw [← norm_exp_quat, hg, norm_coe, Real.exp_zero]
  have hi : (ExpLog.log (g : ℍ)).im = ExpLog.log (g : ℍ) := by ext <;> simp [hr]
  apply ext
  rw [coe_exp, log, ImaginaryQuaternion.quat_im, hi, hg]

theorem diag_exp (t : ℝ) :
    diag (Circle.exp t) = exp (t • ImaginaryQuaternion.Z) := by
  apply ext
  rw [coe_exp, coe_diag, Circle.coe_exp, Complex.exp_eq_exp_ℂ]
  change Quaternion.ofComplex _ = _
  rw [NormedSpace.map_exp Quaternion.ofComplex
      Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional]
  congr 1
  ext <;> simp [ImaginaryQuaternion.Z]

end Sp1

namespace CircleLie

def log (z : Circle) : ℝ := (ExpLog.log (z : ℂ)).im

theorem log_exp : ∀ᶠ t in 𝓝 (0 : ℝ), log (Circle.exp t) = t := by
  have h : Tendsto (fun t : ℝ => (t:ℂ) * Complex.I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.fun_mul continuous_const (g := fun _ => Complex.I)).tendsto 0
  filter_upwards [h.eventually ExpLog.log_exp] with t ht
  rw [log, Circle.coe_exp, Complex.exp_eq_exp_ℂ, ht]; simp

theorem exp_log : ∀ᶠ z in 𝓝 (1 : Circle), Circle.exp (log z) = z := by
  have h : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  filter_upwards [(h.tendsto 1).eventually ExpLog.exp_log] with z hz
  rw [← Complex.exp_eq_exp_ℂ] at hz
  have hr : (ExpLog.log (z : ℂ)).re = 0 := by
    apply Real.exp_injective
    rw [← Complex.norm_exp, hz, Circle.norm_coe, Real.exp_zero]
  have hi : ((log z : ℝ) : ℂ) * Complex.I = ExpLog.log (z : ℂ) := by
    apply Complex.ext <;> simp [log, hr]
  exact Circle.ext (by rw [Circle.coe_exp, hi, hz])

end CircleLie

end Yamabe.Monopole

end
end OAI

namespace OAI

/-!
# Lie group structures on Circle and Sp1
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole
open Manifolds Filter Topology
open scoped Quaternion ContDiff

/- Auxiliary: an ambient analytic extension suffices. -/
private theorem sa_ambient {X Y E F : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : X → E} {j : Y → F} (hi : Continuous i) (hj : Topology.IsEmbedding j)
    (g : E → F) {f : X → Y} (x : X) (he : ∀ y, g (i y) = j (f y))
    (hg : ContDiffAt ℝ ω g (i x)) :
    letI := Space.induced i hi
    letI := Space.induced j hj.continuous
    SmoothAt ⊤ f x := by
  let := Space.induced i hi
  let := Space.induced j hj.continuous
  have hd := hg.eventually (by decide)
  constructor
  filter_upwards [((hi.tendsto x).eventually hd).filter_mono nhdsWithin_le_nhds] with y hy
  refine ⟨?_, ⟨fun _ => (0 : F), Eventually.of_forall fun _ => continuousAt_const,
    Eventually.of_forall fun _ => rfl⟩, fun k _ => ?_⟩
  · apply ContinuousAt.continuousWithinAt
    rw [hj.continuousAt_iff, show j ∘ f = g ∘ i from funext fun z => (he z).symm]
    exact hy.continuousAt.comp hi.continuousAt
  · refine ⟨fun _ => g, ?_, Eventually.of_forall he⟩
    change Parametric k (fun _ => g) (0 : E) (i y)
    filter_upwards [continuousAt_snd.eventually (hy.eventually (by decide))] with z hz
    refine ⟨hz.of_le le_top, fun m _ => ?_⟩
    exact (hz.continuousAt_iteratedFDeriv (k:=m) le_top).comp continuousAt_snd

namespace Sp1

instance : Space Sp1 := Space.induced coe continuous_coe
instance : Unparameterized Sp1 := ⟨fun _ _ => rfl⟩

def qstar : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap {
    toFun := star
    map_add' := star_add
    map_smul' := by intros; ext <;> simp
  }

@[simp] theorem qstar_apply (q : ℍ) : qstar q = star q := rfl

instance : SmoothGroup Sp1 where
  smooth_mul x :=
    sa_ambient (continuous_coe.prodMap continuous_coe) isometry_coe.isEmbedding
      (fun q => q.1 * q.2) x (fun _ => rfl) (by fun_prop)
  smooth_inv x :=
    sa_ambient continuous_coe isometry_coe.isEmbedding
      qstar x (fun g => (coe_inv g).symm) (by fun_prop)

theorem smooth_coe : Smooth ⊤ coe :=
  fun x => sa_ambient continuous_coe .id id x (fun _ => rfl) contDiffAt_id

theorem smooth_exp : Smooth ⊤ exp :=
  fun x => sa_ambient continuous_id isometry_coe.isEmbedding
    (fun v => NormedSpace.exp (ImaginaryQuaternion.quat v)) x (fun _ => rfl)
    ((ExpLog.contDiff_exp ω).comp ImaginaryQuaternion.quat.contDiff).contDiffAt

theorem sa_log : SmoothAt ⊤ log 1 :=
  sa_ambient continuous_coe .id (ImaginaryQuaternion.im ∘ ExpLog.log) 1 (fun _ => rfl)
    (ImaginaryQuaternion.im.contDiff.contDiffAt.comp _ ExpLog.contDiffAt_log)

end Sp1

namespace CircleLie

theorem embed : IsEmbedding (fun z : Circle => (z : ℂ)) := .subtypeVal

instance : Space Circle := Space.induced _ embed.continuous
instance : Unparameterized Circle := ⟨fun _ _ => rfl⟩

instance : SmoothGroup Circle where
  smooth_mul x :=
    sa_ambient (embed.continuous.prodMap embed.continuous) embed
      (fun q => q.1 * q.2) x (fun _ => rfl) (by fun_prop)
  smooth_inv x :=
    sa_ambient embed.continuous embed
      Complex.conjCLE x (fun z => (Circle.coe_inv_eq_conj z).symm) (by fun_prop)

theorem smooth_coe : Smooth ⊤ (fun z : Circle => (z : ℂ)) :=
  fun x => sa_ambient embed.continuous .id id x (fun _ => rfl) contDiffAt_id

theorem smooth_exp : Smooth ⊤ Circle.exp :=
  fun x => sa_ambient (Y:=Circle) (f:=Circle.exp) continuous_id embed (fun t : ℝ => NormedSpace.exp ((t:ℂ) * Complex.I)) x
    (by simp [Circle.coe_exp, Complex.exp_eq_exp_ℂ])
    ((ExpLog.contDiff_exp ω).comp (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I)))).contDiffAt

theorem sa_log : SmoothAt ⊤ log 1 :=
  sa_ambient embed.continuous .id (Complex.im ∘ ExpLog.log) 1 (fun _ => rfl)
    (Complex.imCLM.contDiff.contDiffAt.comp _ ExpLog.contDiffAt_log)

end CircleLie

namespace Sp1

theorem smooth_diag : Smooth ⊤ diag :=
  fun x => sa_ambient CircleLie.embed.continuous isometry_coe.isEmbedding
    Quaternion.ofComplex x (fun _ => rfl)
    Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt

def diagG : Circle →G Sp1 := ⟨diag, smooth_diag⟩

@[simp] theorem diagG_apply (z : Circle) : diagG z = diag z := rfl

end Sp1

namespace Sp1

@[reducible] instance : LieGroup Sp1 :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := ImaginaryQuaternion
    exp := exp
    log := log
    smooth_exp := smooth_exp
    smoothAt_log := sa_log
    log_exp_eventually := log_exp
    exp_log_eventually := exp_log
    exp_add_smul := exp_add_smul
  }

theorem lie_exp : Lie.exp Sp1 = exp := rfl

theorem lie_log : Lie.log Sp1 = log := rfl

example : Lie Sp1 = ImaginaryQuaternion := by with_reducible rfl

end Sp1

namespace CircleLie

@[reducible] instance : LieGroup Circle :=
  LieGroup.of {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := ℝ
    exp := Circle.exp
    log := log
    smooth_exp := smooth_exp
    smoothAt_log := sa_log
    log_exp_eventually := log_exp
    exp_log_eventually := exp_log
    exp_add_smul := fun s t x => by rw [add_smul, Circle.exp_add]
  }

theorem lie_exp : Lie.exp Circle = Circle.exp := rfl

theorem lie_log : Lie.log Circle = log := rfl

example : Lie Circle = ℝ := by with_reducible rfl

end CircleLie

end Yamabe.Monopole

end

end OAI
