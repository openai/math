module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.TorusCap.BoundaryGauge.Matrix
public import OAI.Yamabe.TorusCap.BoundaryGauge.Algebra
import OAI.Yamabe.TorusCap.BoundaryGauge.Estimates
import OAI.Yamabe.TorusCap.BoundaryFieldSliceFourier
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
# Matrix-valued covariant gap estimate

Apply the Fourier mode estimate in Hilbert–Schmidt norm and absorb in L².
-/

set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge.Matrix

open Filter MeasureTheory
open Yamabe Manifolds Sobolev OAI.Yamabe.Boundary
open scoped Yamabe.NormedInstances

private abbrev K := Fin 3 → ℤ

private theorem freq_top : Tendsto (fun k : K => ∑ i, (freq k (Hexagonal.e i))^2)
    cofinite atTop := by
  rw [← cocompact_eq_cofinite]
  obtain ⟨C, hC, hc⟩ := bound_mu
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop (C * (1+b)))] with k hk
  have hm : 1+b ≤ mu k :=
    le_of_mul_le_mul_left (hk.trans ((le_add_of_nonneg_left zero_le_one).trans (hc k))) hC
  have hsq : mu k ≤ (mu k)^2 := by
    rw [sq]; exact le_mul_of_one_le_right (mu_pos k).le (one_le_mu k)
  exact le_of_add_le_add_left (hm.trans (hsq.trans (mu_sq _).le))

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

private theorem pair_inner (x y : CoefficientPair F) :
    inner ℝ x y = inner ℝ x.fst y.fst + inner ℝ x.snd y.snd :=
  WithLp.prod_inner_apply x y

private theorem skew_J : Skew (CoefficientPair.J (E := F)) := by
  intro x y
  simp only [pair_inner, CoefficientPair.fst_J, CoefficientPair.snd_J,
    inner_neg_left, inner_neg_right]
  abel

private theorem skew_map {A : F →L[ℝ] F} (h : Skew A) : Skew (CoefficientPair.map A) := by
  intro x y
  simp only [pair_inner, CoefficientPair.fst_map, CoefficientPair.snd_map]
  rw [h, h, neg_add]

variable (e : R ≃L[ℝ] F) (c : Fin 3 → R)

private def S (i : Fin 3) : F →L[ℝ] F :=
  e.toContinuousLinearMap ∘L
    (ContinuousLinearMap.mul ℝ R (c i) - (ContinuousLinearMap.mul ℝ R).flip (c i)) ∘L
    e.symm.toContinuousLinearMap

private theorem S_apply (i) (x) :
    S e c i (e x) = e (c i * x - x * c i) := by
  simp [S]

private def P (k : K) (i : Fin 3) : CoefficientPair F →L[ℝ] CoefficientPair F :=
  freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (S e c i)

variable [FiniteDimensional ℝ F]

private theorem parseval {f : Tor3 → F} (hf : Continuous f) :
    HasSum (fun k => ‖cfPair f k‖^2 / 2) (∫ y, ‖f y‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using! hasSum_cfPair_inner hf hf

private theorem cfD {u : Tor3 → R} (hu : Smooth 1 u) (i) (k) :
    cfPair (e ∘ D c i u) k = P e c k i (cfPair (e ∘ u) k) := by
  have he : e ∘ D c i u = sliceDerivative i (e ∘ u) + (fun y => S e c i ((e ∘ u) y)) := by
    funext y
    have hs : sliceDerivative i (e ∘ u) y = e (sliceDerivative i u y) :=
      sliceDerivative_clm hu e.toContinuousLinearMap i y
    simp only [Function.comp_apply, D, map_add, Pi.add_apply, hs, S_apply]
  have hv : Smooth 1 (e ∘ u) := hu.clm e.toContinuousLinearMap
  rw [he, cfPair_add (g := fun y => S e c i ((e ∘ u) y))
    (continuous_sliceDerivative hv i) ((S e c i).continuous.comp hv.continuous),
    cfPair_sliceDerivative hv, cfPair_clm hv.continuous]
  rfl

private theorem cfLap {u : Tor3 → R} (hu : Smooth 1 u)
    (hD : ∀ i, Smooth 1 (D c i u)) (k) :
    cfPair (e ∘ lap c u) k =
      ∑ i, P e c k i (P e c k i (cfPair (e ∘ u) k)) := by
  have he : e ∘ lap c u = ∑ i, e ∘ D c i (D c i u) := by
    funext y
    simp only [Function.comp_apply, lap, div, map_sum, Finset.sum_apply]
  rw [he, cfPair_sum (fun i _ => e.continuous.comp (continuous_D c (hD i) i))]
  exact Finset.sum_congr rfl fun i _ => by rw [cfD e c (hD i), cfD e c hu]

private theorem gap_of_skew
    (hS : ∀ i, Skew (S e c i)) :
    ∃ δ > 0, Gap c δ := by
  obtain ⟨A, hA, h⟩ := Symbol.uniform (P := P e c)
    (fun k i => show P e c k i =
      freq k (Hexagonal.e i) • CoefficientPair.J + CoefficientPair.map (S e c i) from rfl)
    skew_J CoefficientPair.norm_J (fun i => skew_map (hS i)) freq_top
  obtain ⟨δ, hδ, hgap⟩ := absorb (ι := Fin 3) (volume (α := Tor3)) e hA
  refine ⟨δ, hδ, fun u hu hD hpt => ?_⟩
  have hl : Continuous (lap c u) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_D c (hD i) i
  refine hgap (fun i => D c i u) (lap c u) (fun i => (hD i).continuous) hl ?_ hpt
  refine energy_sum (u := fun i => e ∘ D c i u) (l := e ∘ lap c u)
    volume (fun i => e.continuous.comp (hD i).continuous)
    (fun i k => ‖cfPair (e ∘ D c i u) k‖^2) (fun k => ‖cfPair (e ∘ lap c u) k‖^2)
    (fun i => parseval (e.continuous.comp (hD i).continuous))
    (parseval (e.continuous.comp hl)) (fun k => ?_)
  simp only [cfD e c hu, cfLap e c hu hD]
  exact h k _

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

public theorem gap (c : Fin 3 → E →L[ℝ] E)
    (hc : ∀ i, Skew (c i)) :
    ∃ δ > 0, Gap c δ := by
  apply gap_of_skew (HS.lift E) c
  intro i x y
  obtain ⟨x, rfl⟩ := (HS.lift E).surjective x
  obtain ⟨y, rfl⟩ := (HS.lift E).surjective y
  rw [S_apply, S_apply]
  exact HS.skew_comm (hc i) x y

end Yamabe.TorusCap.BoundaryGauge.Matrix

end

end OAI
