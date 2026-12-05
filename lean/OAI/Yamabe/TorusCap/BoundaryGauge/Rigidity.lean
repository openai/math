module
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
import OAI.Yamabe.TorusCap.LowModeAnalysis.ParallelProducts
import OAI.Yamabe.TorusCap.TangentialDerivative
import OAI.Yamabe.Monopole.GaugeGroupAd
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.TorusCap.BoundaryGauge.Estimates

namespace OAI

/-!
# Small-flat rigidity

See public docs.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.TorusCap

open Yamabe Manifolds Monopole Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace BoundaryGauge.Rigidity

/-! ### Flatness equation as boundary Hessian plus quadratic -/

def Q : TangentialFiber →L[ℝ] TangentialFiber →L[ℝ] TangentialFiber :=
  ∑ i, ContinuousLinearMap.compL ℝ _ _ _ (TangentialFiber.vec i) ∘L
    GaugeAlgebra.bracket.bilinearComp (TangentialFiber.connectionComponent (i+1)) (TangentialFiber.connectionComponent (i+2))

theorem Q_a (x y : TangentialFiber) (i : Fin 3) :
    (Q x y).connection i = GaugeAlgebra.bracket (x.connection (i+1)) (y.connection (i+2)) := by
  simp [Q, Pi.single_apply]

theorem Q_v (x y : TangentialFiber) : (Q x y).spinor = 0 := by
  simp [Q]

theorem Q_action (g : GaugeGroup) (x y : TangentialFiber) :
    Q (TangentialFiber.uniformAct g x) (TangentialFiber.uniformAct g y) = TangentialFiber.uniformAct g (Q x y) := by
  apply TangentialFiber.ext
  · intro i
    simp only [Q_a, TangentialFiber.a_uniformAct, ← GaugeGroup.lie_ad]
    exact (Lie.Ad_ad GaugeGroup g _ _).symm
  · simp only [Q_v, TangentialFiber.v_uniformAct, map_zero]

theorem curl (w : Fin 3 → TangentialFiber) (i : Fin 3) :
    (∑ j, TangentialFiber.sym j (w j)).connection i =
      (w (i+1)).connection (i+2) - (w (i+2)).connection (i+1) := by
  simp only [TangentialFiber.a_sum, Finset.sum_apply, TangentialFiber.a_sym, Pi.sub_apply, Pi.single_apply]
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp +decide <;> abel

theorem b_flat (t : TorusAngles) (u : TangentialTrace) (hf : Flat u) (y : Tor3) :
    let a := u - referenceTrace t
    boundaryHessian t a y = -Q (a y) (a y) := by
  intro a
  have av (z) : (a z).spinor = 0 := by simp [a, hf.1]
  have dv (i) : (sliceDerivative i a y).spinor = 0 := by
    rw [← TangentialFiber.vL_apply, ← sliceDerivative_clm a.smooth]
    simp_rw [TangentialFiber.vL_apply, av, sliceDerivative_const]
  have d (i) : sliceDerivative i a y = sliceDerivative i u y := by
    rw [TangentialTrace.sliceDerivative_sub, show ⇑(referenceTrace t) = (fun _ => flatReference t) from funext (referenceTrace_apply _),
      sliceDerivative_const, sub_zero]
  unfold boundaryHessian
  apply TangentialFiber.ext
  · intro i
    rw [curl (fun j => nablaTangentialFiber t j a y), TangentialFiber.a_neg, Pi.neg_apply, Q_a]
    let j := i+1
    let k := i+2
    simp only [nablaTangentialFiber, d, TangentialFiber.a_add, Pi.add_apply, TangentialFiber.a_adjoint]
    simp only [a, TangentialTrace.sub_apply, referenceTrace_apply, TangentialFiber.a_sub, Pi.sub_apply, map_sub, sub_apply,
      TangentialFiber.bracket_center]
    rw [Lie.ad_skew CoveringGaugeGroup ((u y).connection j) ((flatReference t).connection k)]
    rw [sub_eq_iff_eq_add.mp ((eq_neg_of_add_eq_zero_left (hf.2 j k y)))]
    abel
  · simp [nablaTangentialFiber, av, dv, Q_v]

/-! ### Signed hard bands relative to frozen center -/

open TangentialTrace

variable (r t : TorusAngles) (a : TangentialTrace) (s : SpectralComponent)

def band : TangentialTrace := projection t s (a - projection r .low a)

theorem proj_band : projection t s (band r t a s) = band r t a s := by
  simp [band]

theorem lowMode_band : projection r .low (band r t a s) = 0 := by
  unfold band
  rw [← projection_comm_lowMode]
  simp

theorem split (ha : Coulomb t a)
    (hs : projection t .low (projection r .low a) = projection t .low a) :
    a - projection r .low a = band r t a .positive + band r t a .negative := by
  have h := projection_split t (a - projection r .low a)
  rwa [map_sub (projection t .low), hs, sub_self, add_zero, map_sub (projection t .longitudinal), projection_comm_lowMode,
    (projection_longitudinal_eq_zero_iff ..).mpr ha, map_zero, sub_self, add_zero, eq_comm] at h

theorem energy_sub (u v w : TangentialTrace) :
    energyB t (u - v) w = energyB t u w - energyB t v w := by
  simp only [energyB, TangentialTrace.b_sub, inner_sub_left]
  exact integral_sub
    (((continuous_boundaryHessian u.smooth t).inner w.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((continuous_boundaryHessian v.smooth t).inner w.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

theorem energy_band :
    energyB t (band r t a s) (band r t a s) = energyB t a (band r t a s) := by
  nth_rw 1 [band]
  rw [energyB_projection t s _ (band r t a s), proj_band, energy_sub, energyB_projection_lowMode,
    lowMode_band]
  simp [energyB]

/-! ### Rigidity -/

public theorem parallel_of_flat_small (r : TorusAngles) :
    ∃ δ > 0, ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace, Flat u →
      Coulomb t (u - referenceTrace t : TangentialTrace) →
      (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      Parallel r (u - referenceTrace t : TangentialTrace) := by
  obtain ⟨c, hc, hp⟩ := energyB_pos_gap r
  obtain ⟨d, hd, hn⟩ := energyB_neg_gap r
  obtain ⟨δ, hδ, hr⟩ := rigid (X := Tor3) volume Q (lt_min hc hd)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp, hn, eventually_projection_lowMode r] with t hp hn hs
  intro u hf hcoul hδ
  let a := u - referenceTrace t
  let s := projection r .low a
  let p := band r t a .positive
  let n := band r t a .negative
  have ha (y) : ‖a y‖ ≤ δ := by rw [TangentialTrace.sub_apply]; exact hδ y
  have hpar := parallel_projection_lowMode r a
  suffices ⇑a = ⇑s by rw [this]; exact hpar
  apply hr a s p n (boundaryHessian t a) s.continuous p.continuous n.continuous
    (continuous_boundaryHessian a.smooth t) ha (norm_projection_lowMode_le r a ha) _ (b_flat t u hf)
  · simp_rw [← TangentialTrace.sub_apply]
    exact integral_inner_apply₂ (fun x y => Q x y) Q_action hpar hpar (w := p - n)
      (by rw [map_sub, lowMode_band, lowMode_band, sub_self])
  · change _ ≤ energyB t a p
    rw [← energy_band]
    exact (mul_le_mul_of_nonneg_right (min_le_left c d)
      (integral_nonneg fun y => sq_nonneg _)).trans (hp p (proj_band ..) (lowMode_band ..))
  · change _ ≤ -energyB t a n
    rw [← energy_band]
    exact (mul_le_mul_of_nonneg_right (min_le_right c d)
      (integral_nonneg fun y => sq_nonneg _)).trans (hn n (proj_band ..) (lowMode_band ..))
  · intro y
    rw [← TangentialTrace.sub_apply, ← TangentialTrace.add_apply, split r t a hcoul (hs _)]
end BoundaryGauge.Rigidity
end Yamabe.TorusCap

end
end OAI

namespace OAI

/-! Small-flat rigidity up to parallel modes. -/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Filter Topology

/-- Any small, flat, Coulomb trace near the axial reference at t differs
from that reference by parallel modes. Uniform version valid as t varies
near fixed r, using r-parallel modes. -/
theorem parallel_of_flat_small (r : TorusAngles) :
    ∃ δ > 0, ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace, Flat u →
      Coulomb t (u - referenceTrace t : TangentialTrace) →
      (∀ y, ‖u y - referenceTrace t y‖ ≤ δ) →
      Parallel r (u - referenceTrace t : TangentialTrace) :=
  BoundaryGauge.Rigidity.parallel_of_flat_small r

end Yamabe.TorusCap

end

end OAI
