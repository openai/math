module

public import OAI.NumberTheory.Langlands.PoissonPush
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Matrix entries for projected Poisson density
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.SU2

open MeasureTheory.Langlands
open _root_.MeasureTheory

variable {r : ℝ}

private lemma int_cts {E : Type*} [NormedAddCommGroup E]
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {f : SU2 → E} (hf : Continuous f) :
    Integrable f (poissonMeasure r) :=
  letI := probability_poissonMeasure hr
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma integral_density {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (d : α → ℝ) (hd : Measurable d) (h0 : ∀ x, 0 ≤ d x)
    (f : α → ℂ) :
    ∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (d x)) =
      ∫ x, (d x : ℂ) * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), Complex.real_smul]

private lemma integral_act (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X : UDual SU2) (v : X.Space) :
    ∫ u, X.act u v ∂poissonMeasure r = ((r : ℂ)^(X.dim - 1) / X.dim) • v := by
  ext i : 1
  change EuclideanSpace.proj i _ = _ * v i
  rw [← (EuclideanSpace.proj i).integral_comp_comm (int_cts hr (X.urep.continuous_act v))]
  change ∫ u, ∑ j, X.ρ u i j * v j ∂poissonMeasure r = _
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
    simp [poissonMeasure, integral_density _ _ (measurable_poisson _) (poisson_nonneg hr.1),
      integral_poisson_entry hr, ite_mul]
  · exact fun j _ => int_cts hr ((X.coeff i j).continuous.mul continuous_const)

private lemma integral_act' (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X : URep SU2) (hX : X.Simple) (v : X.Space) :
    ∫ u, X.act u v ∂poissonMeasure r = ((r : ℂ)^(X.dim - 1) / X.dim) • v := by
  let Y : UDual SU2 := ⟨X.cl, X.cl_iso.simple.mpr hX⟩
  have hi : X.rep.Iso Y.rep := X.cl_iso.symm
  have hd : X.dim = Y.dim := X.dim_rep.symm.trans (hi.dim.trans Y.urep.dim_rep)
  obtain ⟨e⟩ := hi
  let t : X.Space ≃ₗ[ℂ] Y.Space := e.toLinearEquiv
  let f := t.toLinearMap.toContinuousLinearMap
  have hf (u) : f (X.act u v) = Y.act u (f v) := LinearMap.congr_fun (e.isIntertwining' u) v
  apply (show Function.Injective f from t.injective)
  rw [← f.integral_comp_comm (int_cts hr (X.continuous_act v)), map_smul]
  simp_rw [hf]
  rw [integral_act hr]
  congr 1
  rw [hd]

private lemma integral_entry (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (X : URep SU2) (hX : X.Simple) (i j : Fin X.dim) :
    ∫ u, X.ρ u i j ∂poissonMeasure r =
      if i = j then (r : ℂ)^(X.dim - 1) / X.dim else 0 := by
  let v : X.Space := EuclideanSpace.single j 1
  simp_rw [← X.act_single]
  change ∫ u, EuclideanSpace.proj i (X.act u v) ∂poissonMeasure r = _
  rw [(EuclideanSpace.proj i).integral_comp_comm (int_cts hr (X.continuous_act v)),
    integral_act' hr X hX]
  simp [v]

variable {G : Type*} [Group G] [TopologicalSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {σ : SU2 →ₜ* G}

/-- Matrix coefficient formula on the quotient, endpoint included. -/
public theorem integral_poissonPush_entry (hσ : Function.Surjective σ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (X : UDual G) (i j : Fin X.dim) :
    ∫ g, (poissonPush σ r g : ℂ) * X.ρ g i j ∂haarProb G =
      if i = j then (r : ℂ)^(X.dim - 1) / X.dim else 0 := by
  rw [← integral_density _ _ (measurable_poissonPush hσ r) (poissonPush_nonneg _ hr.1),
    ← map_poissonMeasure hσ hr]
  refine (integral_map (map_continuous σ).measurable.aemeasurable
      (X.coeff i j).continuous.aestronglyMeasurable).trans ?_
  let Y : URep SU2 := ⟨X.dim, X.ρ.comp σ.toMonoidHom,
    X.urep.continuous_ρ.comp (map_continuous σ), fun _ => X.urep.unitary _⟩
  apply integral_entry hr Y
  apply Y.rep.simple_iff.mpr
  refine ⟨X.simple.dim_pos, fun S => ?_⟩
  have h (g) : ∀ v ∈ S.toSubmodule, X.rep.ρ g v ∈ S.toSubmodule := by
    obtain ⟨u, rfl⟩ := hσ g
    exact S.apply_mem_toSubmodule u
  let T : X.rep.Subrep := ⟨S.toSubmodule,h⟩
  rcases X.simple.eq_bot_or_top T with h|h <;>
    [left; right] <;> ext v <;> change v ∈ T ↔ _ <;> rw [h] <;> rfl


public theorem lintegral_poissonPush (hσ : Function.Surjective σ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ g, ENNReal.ofReal (poissonPush σ r g) ∂haarProb G = 1 := by
  have := probability_poissonMeasure hr
  simpa [Measure.map_apply (map_continuous σ).measurable, withDensity_apply] using
    congrArg (fun μ => μ Set.univ) (map_poissonMeasure hσ hr).symm

public theorem integrable_poissonPush (hσ : Function.Surjective σ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (poissonPush σ r) (haarProb G) := by
  refine ⟨(measurable_poissonPush hσ _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (poissonPush_nonneg _ hr.1)),
    lintegral_poissonPush hσ hr]
  exact ENNReal.one_lt_top

end OAI.NumberTheory.Langlands.SU2
