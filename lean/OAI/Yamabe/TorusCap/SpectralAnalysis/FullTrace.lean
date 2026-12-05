module

public import OAI.Yamabe.TorusCap.SpectralAnalysis.Spectral

namespace OAI

/-!
# Full trace spectral splitting
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

lemma ft_inner (t s u v) : ⟪FullTrace.spectral t s u, v⟫ = ⟪u, FullTrace.spectral t s v⟫ := by
  rw [ft_eq]
  exact (ft_dec t).inner ..

lemma ft_twice (t s u) :
    FullTrace.spectral t s (FullTrace.spectral t s u) = FullTrace.spectral t s u := by
  rw [ft_eq]
  exact (ft_dec t).idemp ..

lemma ft_disjoint (t) {s r} (h : Disjoint s r) (u) :
    FullTrace.spectral t s (FullTrace.spectral t r u) = 0 :=
  Modes.ext_block fun k => by
    rw [block_ft, block_ft, spectralProjection_disjoint (BoundaryFiber.hessianBlock_symm t k) h, map_zero]

lemma ft_l2inner (t s) (u v : FullTrace) :
    (∫ y, ⟪(FullTrace.spectral t s u).eval y, v.eval y⟫) =
      ∫ y, ⟪u.eval y, (FullTrace.spectral t s v).eval y⟫ := by
  apply (hasSum_cfPair_inner (continuous_ft _) (continuous_ft _)).unique
  apply (hasSum_cfPair_inner (continuous_ft _) (continuous_ft _)).congr_fun
  intro k
  rw [cf_ft, cf_ft, cf_ft, cf_ft, block_ft, block_ft, inner_spectralProjection]

private lemma pm : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
  Set.disjoint_left.mpr fun _ hx hy => (Set.mem_Ioi.mp hx).not_gt hy

private lemma ps : Disjoint (Set.Ioi (0 : ℝ)) {0} := by simp

private lemma ms : Disjoint (Set.Iio (0 : ℝ)) {0} := by simp

lemma block_plus (t k u) :
    Modes.block k (plus t u) =
      spectralProjection (BoundaryFiber.hessianBlock t k) (Set.Ioi 0) (Modes.block k u) := by
  rw [FullTrace.plus_def, block_ft]

lemma inner_plus (t : TorusAngles) (u v : FullTrace) :
    ⟪plus t u, v⟫ = ⟪u, plus t v⟫ := by
  rw [FullTrace.plus_def, ft_inner]

lemma l2inner_plus (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(plus t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (plus t v).eval y⟫ := by
  rw [FullTrace.plus_def, ft_l2inner]

lemma plus_plus (t : TorusAngles) (u : FullTrace) : plus t (plus t u) = plus t u := by
  rw [FullTrace.plus_def, ft_twice]

lemma plus_minus (t : TorusAngles) (u : FullTrace) : plus t (minus t u) = 0 := by
  rw [FullTrace.plus_def, FullTrace.minus_def, ft_disjoint t pm]

lemma plus_lowMode (t : TorusAngles) (u : FullTrace) : plus t (lowMode t u) = 0 := by
  rw [FullTrace.plus_def, FullTrace.lowMode_def, ft_disjoint t ps]

lemma block_minus (t k u) :
    Modes.block k (minus t u) =
      spectralProjection (BoundaryFiber.hessianBlock t k) (Set.Iio 0) (Modes.block k u) := by
  rw [FullTrace.minus_def, block_ft]

lemma inner_minus (t : TorusAngles) (u v : FullTrace) :
    ⟪minus t u, v⟫ = ⟪u, minus t v⟫ := by
  rw [FullTrace.minus_def, ft_inner]

lemma l2inner_minus (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(minus t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (minus t v).eval y⟫ := by
  rw [FullTrace.minus_def, ft_l2inner]

lemma minus_plus (t : TorusAngles) (u : FullTrace) : minus t (plus t u) = 0 := by
  rw [FullTrace.minus_def, FullTrace.plus_def, ft_disjoint t pm.symm]

lemma minus_minus (t : TorusAngles) (u : FullTrace) : minus t (minus t u) = minus t u := by
  rw [FullTrace.minus_def, ft_twice]

lemma minus_lowMode (t : TorusAngles) (u : FullTrace) : minus t (lowMode t u) = 0 := by
  rw [FullTrace.minus_def, FullTrace.lowMode_def, ft_disjoint t ms]

lemma block_lowMode (t k u) :
    Modes.block k (lowMode t u) =
      spectralProjection (BoundaryFiber.hessianBlock t k) {0} (Modes.block k u) := by
  rw [FullTrace.lowMode_def, block_ft]

lemma inner_lowMode (t : TorusAngles) (u v : FullTrace) :
    ⟪lowMode t u, v⟫ = ⟪u, lowMode t v⟫ := by
  rw [FullTrace.lowMode_def, ft_inner]

lemma l2inner_lowMode (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(lowMode t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (lowMode t v).eval y⟫ := by
  rw [FullTrace.lowMode_def, ft_l2inner]

lemma lowMode_plus (t : TorusAngles) (u : FullTrace) : lowMode t (plus t u) = 0 := by
  rw [FullTrace.lowMode_def, FullTrace.plus_def, ft_disjoint t ps.symm]

lemma lowMode_minus (t : TorusAngles) (u : FullTrace) : lowMode t (minus t u) = 0 := by
  rw [FullTrace.lowMode_def, FullTrace.minus_def, ft_disjoint t ms.symm]

lemma lowMode_lowMode (t : TorusAngles) (u : FullTrace) : lowMode t (lowMode t u) = lowMode t u := by
  rw [FullTrace.lowMode_def, ft_twice]

lemma plus_minus_lowMode (t : TorusAngles) (u : FullTrace) : plus t u + minus t u + lowMode t u = u :=
  Modes.ext_block fun k => by
    rw [map_add, map_add, block_plus, block_minus, block_lowMode,
      spectralProjection_pos_neg_zero (BoundaryFiber.hessianBlock_symm t k)]

lemma ft_eq_iff (x y : FullTrace) : x = y ↔ ∀ k, Modes.block k x = Modes.block k y :=
  ⟨by rintro rfl _; rfl, Modes.ext_block⟩

lemma lowMode_eq_self_iff (t : TorusAngles) (u : FullTrace) :
    lowMode t u = u ↔ ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0 := by
  rw [ft_eq_iff, cf_zero (continuous_D t u)]
  simp only [block_lowMode, spectralProjection_zero_mem (BoundaryFiber.hessianBlock_symm t _), cf_D]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
