module

public import OAI.Yamabe.TorusCap.Spectrum.HodgeBlock
public import OAI.Yamabe.TorusCap.Spectrum.Reconstruction
public import OAI.Yamabe.TorusCap.SpectralAnalysis.FullTrace

namespace OAI

/-!
# Physical trace splitting
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

lemma slab (k) :
    Slab (CoefficientPair.map BoundaryFiber.ofTan) (CoefficientPair.map BoundaryFiber.tanL) (CoefficientPair.map BoundaryFiber.normalL)
      (fun t => hessianBlock t k) (fun t => BoundaryFiber.hessianBlock t k)
      (fun t => divBlock t k) (fun t => gradBlock t k) where
  hj := BoundaryFiber.pair_tan_ofTan
  nj := BoundaryFiber.pair_normal_ofTan
  split := BoundaryFiber.pair_inner_def
  sym t := BoundaryFiber.hessianBlock_symm t k
  symB t := hessianBlock_symm t k
  hD t := BoundaryFiber.tan_hessianBlock t k
  nD t := BoundaryFiber.normal_hessianBlock t k
  adj t := inner_divBlock t k
  dB t := div_hessianBlock t k
  Bg t := hessianBlock_grad t k
  ker t r _ := BoundaryFiber.hessianBlock_lowMode t k r

lemma tr_eq_iff (x y : TangentialTrace) :
    x = y ↔ ∀ k, TangentialTrace.block k x = TangentialTrace.block k y :=
  ⟨by rintro rfl _; rfl, TangentialTrace.ext_block⟩

lemma parallel_iff (t) (x : TangentialTrace) : Parallel t x ↔
    ∀ k, BoundaryFiber.hessianBlock t k (CoefficientPair.map BoundaryFiber.ofTan (TangentialTrace.block k x)) = 0 := by
  unfold Parallel
  simp only [cf_zero (continuous_nabla t _ x), cfPair_nablaTangentialFiber (tr_smooth x),
    TangentialTrace.cfPair_eq_block, BoundaryFiber.hessianBlock_ofTan_zero_iff]
  exact forall_comm

local notation:max "R" t:arg => (tan ∘L lowMode t ∘L ofTan)
local notation:max "P" t:arg k:arg => band (hessianBlock t k) (BoundaryFiber.hessianBlock t k)
  (CoefficientPair.map BoundaryFiber.ofTan) (CoefficientPair.map BoundaryFiber.tanL)

lemma block_R (t x k) :
    TangentialTrace.block k (R t x) = P t k .low (TangentialTrace.block k x) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    FullTrace.block_tan, block_lowMode, FullTrace.block_ofTan, (slab k).lowMode]
  rfl

lemma fixed_R (t x) : R t x = x ↔ Parallel t x := by
  rw [tr_eq_iff, parallel_iff]
  exact forall_congr' fun k => by rw [block_R, (slab k).fixed]

lemma proj_lowMode_eq (t) : projection t .low = tan ∘L lowMode t ∘L ofTan := by
  rw [TangentialTrace.projection_lowMode_def]
  apply span_proj
  · intro x y
    exact tr_modes.inner_eq fun k => by rw [block_R, block_R, (slab k).inner_P]
  · intro x hx; exact (fixed_R ..).mpr hx
  · intro x
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    apply (fixed_R ..).mp
    exact TangentialTrace.ext_block fun k => by rw [block_R, block_R, (slab k).idem]

lemma block_proj (k t s x) : TangentialTrace.block k (projection t s x) = P t k s
    (TangentialTrace.block k x) := by
  cases s with
  | positive => rw [TangentialTrace.projection_pos_def, block_tr, (slab k).pos t]
  | negative => rw [TangentialTrace.projection_neg_def, block_tr, (slab k).neg t]
  | low => rw [proj_lowMode_eq, block_R]
  | longitudinal =>
    rw [TangentialTrace.projection_longitudinal_def, ← TangentialTrace.projection_lowMode_def, sub_apply, map_sub,
      block_tr, proj_lowMode_eq, block_R, (slab k).longitudinal t, sub_apply]

lemma slots : OrthogonalSplitting projection where
  orth t s r x := TangentialTrace.ext_block fun k => by
    rw [block_proj, block_proj, (slab k).orth]
    split
    · rw [block_proj]
    · rw [map_zero]
  total t x := TangentialTrace.ext_block fun k => by
    simp only [map_add, block_proj]
    exact (slab k).total ..
  comm t s r x := TangentialTrace.ext_block fun k => by
    simp only [block_proj]
    exact (slab k).comm ..

lemma proj_proj (t : TorusAngles) (s r : SpectralComponent) (u : TangentialTrace) :
    projection t s (projection t r u) = if s = r then projection t s u else 0 :=
  slots.orth ..

lemma idem_proj (t s x) : projection t s (projection t s x) = projection t s x := by
  rw [proj_proj, ite_eq_left rfl]

lemma proj_split (t : TorusAngles) (u : TangentialTrace) :
    projection t .positive u + projection t .negative u + projection t .longitudinal u + projection t .low u = u :=
  slots.total ..

lemma proj_comm_lowMode (t : TorusAngles) (s : SpectralComponent) (r : TorusAngles)
    (u : TangentialTrace) :
    projection t s (projection r .low u) = projection r .low (projection t s u) :=
  slots.comm ..

lemma inner_proj (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    ⟪projection t s u, v⟫ = ⟪u, projection t s v⟫ :=
  tr_modes.inner_eq fun k => by rw [block_proj, block_proj, (slab k).inner_P]

lemma norm_proj_le (t : TorusAngles) (s : SpectralComponent) : ‖projection t s‖ ≤ 1 :=
  norm_idem (inner_proj t s) (idem_proj t s)

lemma proj_lowMode_eq_self_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .low u = u ↔ Parallel t u := by
  rw [proj_lowMode_eq]
  exact fixed_R ..

lemma coulomb_iff (t) (u : TangentialTrace) : Coulomb t u ↔ ∀ k, divBlock t k
    (TangentialTrace.block k u) = 0 := by
  unfold Coulomb
  rw [cf_zero (continuous_div t u)]
  simp only [cfPair_boundaryDiv (tr_smooth u), TangentialTrace.cfPair_eq_block]

lemma proj_longitudinal_eq_zero_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .longitudinal u = 0 ↔ Coulomb t u := by
  rw [tr_eq_iff, coulomb_iff]
  exact forall_congr' fun k => by rw [block_proj, map_zero, (slab k).longitudinal_zero]

lemma boundaryHessian_proj_longitudinal (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (projection t .longitudinal u) y = 0 := by
  revert y
  rw [cf_zero (continuous_B t _)]
  intro k
  rw [cf_B, block_proj, (slab k).B_longitudinal]

lemma boundaryHessian_proj_lowMode (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (projection t .low u) y = 0 := by
  revert y
  rw [cf_zero (continuous_B t _)]
  intro k
  rw [cf_B, block_proj, (slab k).B_lowMode]

lemma tan_lowMode (t : TorusAngles) (u : FullTrace) :
    tan (lowMode t u) = TangentialTrace.projection t .low (tan u) :=
  TangentialTrace.ext_block fun k => by rw [block_proj, FullTrace.block_tan, FullTrace.block_tan,
    block_lowMode, (slab k).lowMode_h]

lemma lowMode_ofTan (t : TorusAngles) (u : TangentialTrace) :
    lowMode t (ofTan u) = ofTan (TangentialTrace.projection t .low u) :=
  Modes.ext_block fun k => by rw [block_lowMode, FullTrace.block_ofTan, FullTrace.block_ofTan,
    block_proj, (slab k).j_lowMode]

lemma plus_reflect_plus (t : TorusAngles) (u : FullTrace) :
    plus t (reflect (plus t u)) = ofTan (TangentialTrace.projection t .positive (tan u)) :=
  Modes.ext_block fun k => by
    rw [block_plus, FullTrace.block_reflect, block_plus, FullTrace.block_ofTan, block_proj,
      (slab k).pos, FullTrace.block_tan, BoundaryFiber.sp_reflect_pos]

lemma minus_reflect_minus (t : TorusAngles) (u : FullTrace) :
    minus t (reflect (minus t u)) = ofTan (TangentialTrace.projection t .negative (tan u)) :=
  Modes.ext_block fun k => by
    rw [block_minus, FullTrace.block_reflect, block_minus, FullTrace.block_ofTan, block_proj,
      (slab k).neg, FullTrace.block_tan, BoundaryFiber.sp_reflect_neg]

lemma plus_reflect_sub (t : TorusAngles) (u : FullTrace) :
    plus t (reflect u) - reflect (minus t u) =
      ofTan (TangentialTrace.projection t .positive (tan u) - TangentialTrace.projection t .negative (tan u)) :=
  Modes.ext_block fun k => by
    rw [map_sub, block_plus, FullTrace.block_reflect, FullTrace.block_reflect, block_minus,
      FullTrace.block_ofTan, map_sub, block_proj, block_proj, (slab k).pos, (slab k).neg,
      FullTrace.block_tan, BoundaryFiber.sp_reflect_diff, sub_apply]

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
