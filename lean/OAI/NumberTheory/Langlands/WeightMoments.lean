module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.NumberTheory.Langlands.HilbRepIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Graph moments

For a harmonic representation, the three entries (`eq:three`,
Paper 3 §10) use the moments against the pullbacks on degrees zero,
two, and one. We provide both real and complex versions.
-/

public section

noncomputable section

open CompactlySupported MeasureTheory

namespace OAI.NumberTheory.Langlands

/-- Real to complex compactly supported continuous functions. -/
def ccOfReal {Y : Type*} [TopologicalSpace Y] : C_c(Y, ℝ) →ₗ[ℝ] C_c(Y, ℂ) where
  toFun f := ⟨⟨fun y => f y, Complex.continuous_ofReal.comp f.continuous⟩,
    f.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  map_add' f g := by ext1; exact Complex.ofReal_add ..
  map_smul' r f := by ext1; exact Complex.ofReal_mul _ _

@[simp] lemma ccOfReal_apply {Y : Type*} [TopologicalSpace Y] (f : C_c(Y, ℝ)) (y : Y) :
    ccOfReal f y = f y := by rfl

namespace HeckeLFunctions

open TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {𝕜 : Type*} [RCLike 𝕜]

lemma integrable_graph_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : C_c(TimeGroup K, 𝕜)) {f : TimeGroup K → E} (hf : Continuous f) :
    Integrable (fun z => b z • f z) (kappa K) :=
  (b.continuous.smul hf).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right

private def integralAgainst {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]
    {f : TimeGroup K → E} (hf : Continuous f) : C_c(TimeGroup K, 𝕜) →ₗ[𝕜] E where
  toFun b := ∫ z, b z • f z ∂kappa K
  map_add' a b := by
    rw [← integral_add (integrable_graph_weight a hf) (integrable_graph_weight b hf)]
    simp [add_smul]
  map_smul' c b := by simp [mul_smul, integral_smul]

/-- Degree-zero moment. -/
def graphMu : C_c(TimeGroup K, 𝕜) →ₗ[𝕜] 𝕜 :=
  integralAgainst (f := fun _ => (1 : 𝕜)) continuous_const

/-- Orientation moment. -/
def graphNu : C_c(TimeGroup K, 𝕜) →ₗ[𝕜] 𝕜 :=
  integralAgainst (f := fun z => (scale z : 𝕜)) (by fun_prop)

lemma graphMu_apply (b : C_c(TimeGroup K, 𝕜)) : graphMu b = ∫ z, b z ∂kappa K := by
  change (∫ z, b z • (1 : 𝕜) ∂kappa K) = _
  simp

lemma graphNu_apply (b : C_c(TimeGroup K, 𝕜)) :
    graphNu b = ∫ z, b z * scale z ∂kappa K := by rfl

lemma graphMu_ofReal (b : C_c(TimeGroup K, ℝ)) :
    graphMu (ccOfReal b) = Complex.ofReal (graphMu b) := by
  simp [graphMu_apply, integral_complex_ofReal]

lemma graphNu_ofReal (b : C_c(TimeGroup K, ℝ)) :
    graphNu (ccOfReal b) = Complex.ofReal (graphNu b) := by
  simp [graphNu_apply, ← Complex.ofReal_mul, integral_complex_ofReal]

variable (H : Harmonic K)

private def graphOpFun (b : C_c(TimeGroup K, ℂ)) : H →L[ℂ] H :=
  pointInt (kappa K) fun z => b z • H.pull z

private lemma graphOpFun_apply (b : C_c(TimeGroup K, ℂ)) (x : H) :
    graphOpFun H b x = integralAgainst (H.continuous_pull x) b := by
  exact pointInt_apply (T := fun z => b z • H.pull z)
    (fun y => integrable_graph_weight b (H.continuous_pull y)) x

/-- Degree-one moment as a bounded operator. -/
def graphOp : C_c(TimeGroup K, ℂ) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun := graphOpFun H
  map_add' := by intros; ext; simp [graphOpFun_apply]
  map_smul' := by intros; ext; simp [graphOpFun_apply]

lemma graphOp_apply (b : C_c(TimeGroup K, ℂ)) (x : H) :
    graphOp H b x = ∫ z, b z • H.pull z x ∂kappa K :=
  graphOpFun_apply H b x

/-- Degree-one moment, real version. -/
def graphOpR : C_c(TimeGroup K, ℝ) →ₗ[ℝ] (H →L[ℝ] H) where
  toFun b := (graphOp H (ccOfReal b)).restrictScalars ℝ
  map_add' := by intros; simp
  map_smul' := by
    intro c b
    rw [map_smul, show c • ccOfReal b = (c : ℂ) • ccOfReal b from rfl, map_smul]
    rfl

lemma graphOpR_eq (b : C_c(TimeGroup K, ℝ)) :
    graphOpR H b = (graphOp H (ccOfReal b)).restrictScalars ℝ := by rfl

lemma graphOpR_apply (b : C_c(TimeGroup K, ℝ)) (x : H) :
    graphOpR H b x = ∫ z, b z • H.pull z x ∂kappa K :=
  graphOp_apply H (ccOfReal b) x

lemma commutes_graphOpR (b : C_c(TimeGroup K, ℝ)) : H.quat.Commutes (graphOpR H b) := by
  intro q x
  let u := (H.quat.act q).toLinearIsometry
  have he (z : TimeGroup K) :
      b z • H.pull z (H.quat.act q x) = u (b z • H.pull z x) := by
    rw [map_smul]
    exact congrArg (fun y => b z • y) (H.commutes_pull z q x)
  rw [graphOpR_apply, graphOpR_apply]
  simp_rw [he]
  exact u.integral_comp_comm _

end HeckeLFunctions

end OAI.NumberTheory.Langlands
