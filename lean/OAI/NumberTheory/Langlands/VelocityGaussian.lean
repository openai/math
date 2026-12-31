module

public import OAI.NumberTheory.Langlands.GradeAccess.Raw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Approx
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.Probability.Langlands.GaussianFourth

/-!
# Gaussian velocity laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess.Valid

open Probability.Langlands

open Filter MeasureTheory GaloisReciprocity Gr
open scoped _root_.Topology

open ProbabilityTheory

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M]
  {U : UFrame I}
  {g : GradeAccess L M} {n : I → ℕ} {c : ∀ i, RankStair (n i) (L i)}
  {D E : ∀ i, Score2 (L i)}

variable {s : I → NNReal} {v : NNReal}

theorem _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Approx.gaussian (hs : Tendsto s U.f (𝓝 v))
    (hD : ∀ᶠ i in U.f, (D i).law = gaussianReal 0 (s i)) :
    Bins.Approx U D := by
  have hz := (((NNReal.continuous_coe.tendsto _).comp hs).pow 2).const_mul (3 : ℝ)
  obtain ⟨C, hC⟩ := exists_gt (3 * (v : ℝ) ^ 2)
  apply Bins.Approx.of_fourth (C := C)
  filter_upwards [hD, hz.eventually (ge_mem_nhds hC)] with i hi hbound
  rw [hi, integral_pow_four_gaussianReal]
  refine ⟨?_, hbound⟩
  have hm : MemLp id (↑(4 : ℕ) : ENNReal) (gaussianReal 0 (s i)) := by
    simpa using memLp_id_gaussianReal 4
  simpa [(by decide : Even (4 : ℕ)).pow_abs] using hm.integrable_norm_pow (by decide)

variable [VelocityKit] (h : g.Valid U c 1)
include h

theorem tendsto_charFun_vel (hD : Bins.Approx U D) (t : ℝ) :
    Tendsto (fun i => charFun (D i).law t) U.f (𝓝 (charFun (g.vel D).law t)) := by
  simp_rw [charFun_eq_integral_innerProbChar]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (h.tendsto_law_vel hD) (BoundedContinuousFunction.innerProbChar t)

theorem vel_gaussian (hs : Tendsto s U.f (𝓝 v))
    (hD : ∀ᶠ i in U.f, (D i).law = gaussianReal 0 (s i)) :
    (g.vel D).law = gaussianReal 0 v := by
  apply Measure.ext_of_charFun
  funext t
  refine tendsto_nhds_unique (h.tendsto_charFun_vel (.gaussian hs hD) t) ?_
  have hc : Continuous (fun w => charFun (gaussianReal 0 w) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  refine ((hc.tendsto _).comp hs).congr' ?_
  filter_upwards [hD] with i hi
  rw [hi]
  rfl

end OAI.NumberTheory.Langlands.GradeAccess.Valid
