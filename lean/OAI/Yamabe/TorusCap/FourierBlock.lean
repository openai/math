module
public import OAI.Yamabe.TorusCap.FourierExpansion
public import OAI.Yamabe.TorusCap.SpectrumFiniteProjections
public import OAI.Yamabe.TorusCap.FourierBlockData
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceFourier

namespace OAI

/-! Finite-dimensional Hodge identities for the augmented Hessian. -/

noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 8

namespace BoundaryFiber.HodgeIdentities

/-! ## Abstract finite-dimensional Hodge identities

Notation:
* augmented Hessian A;
* tangential Hessian B;
* projection t (forget normal) with section j;
* reflection R in the tangential hyperplane, negating the normal.

Here we isolate just the algebra used in the spectral identities.
-/

section Hodge

variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private structure HodgeData
    (A : E →L[ℝ] E) (B : F →L[ℝ] F)
    (t : E →L[ℝ] F) (j : F →L[ℝ] E) (R : E →L[ℝ] E) : Prop where
  symmA : A.toLinearMap.IsSymmetric
  symmB : B.toLinearMap.IsSymmetric
  tan : ∀ y, t (j y) = y
  reflect : ∀ y, R (j y) = j y
  project : ∀ x, B (t (A x)) = B (B (t x))
  lift : ∀ y, A (j (B y)) = j (B (B y))
  anticomm : ∀ x, B (t x) = 0 → A (R x) = -R (A x)

namespace HodgeData

variable [FiniteDimensional ℝ E]
variable {A : E →L[ℝ] E} {B : F →L[ℝ] F}
  {t : E →L[ℝ] F} {j : F →L[ℝ] E} {R : E →L[ℝ] E}
  (g : HodgeData A B t j R)
include g

/-- Check identities on two types of A-eigenvectors.
The first type is simultaneously a B-eigenvector.
The second type has tangential projection in ker B. -/
private theorem induction
    {motive : E → Prop} (z : E)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tangential : ∀ (r : ℝ) y,
      A (j y) = r • j y → B y = r • y → motive (j y))
    (other : ∀ (r : ℝ) x,
      A x = r • x → B (t x) = (0 : ℝ) • t x → A (R x) = (-r) • R x → motive x) :
    motive z := by
  have other' (r : ℝ) x (ha : A x = r • x) (hb : B (t x) = 0) : motive x :=
    other r x ha (by rw [hb, zero_smul])
      (by rw [g.anticomm _ hb, ha, map_smul, neg_smul])
  refine eigen_induction g.symmA z ?_ add
  intro x r ha
  have hb : B (B (t x)) = r • B (t x) := by rw [← g.project, ha, map_smul, map_smul]
  by_cases hr : r = 0
  · refine other' r x ha ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
    have h : ⟪B (t x), B (t x)⟫ = ⟪t x, B (B (t x))⟫ := g.symmB _ _
    rw [h, hb, hr, zero_smul, inner_zero_right]
  let y := r⁻¹ • B (t x)
  have hy₁ : r • y = B (t x) := smul_inv_smul₀ hr _
  have hyB : B y = r • y := by
    rw [hy₁]
    unfold y
    rw [map_smul, hb, inv_smul_smul₀ hr]
  have hyA : A (j y) = r • j y := by
    rw [← map_smul, hy₁]
    unfold y
    rw [map_smul, map_smul, g.lift, hb, map_smul, inv_smul_smul₀ hr]
  rw [← sub_add_cancel x (j y)]
  refine add _ _ (other' r _ ?_ ?_) (tangential r y hyA hyB)
  · rw [map_sub, ha, hyA, smul_sub]
  · rw [map_sub, g.tan, map_sub, hyB, hy₁, sub_self]

private theorem zero_reflect (x : E) :
    spectralProjection A {0} (R x) = R (spectralProjection A {0} x) := by
  classical
  induction x using g.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tangential r y ha hb =>
    rw [g.reflect, spectralProjection_eigen g.symmA ha]
    split <;> simp only [map_zero, g.reflect]
  | other r x ha hb hr =>
    rw [spectralProjection_eigen g.symmA ha, spectralProjection_eigen g.symmA hr]
    by_cases e : r = 0 <;> simp [e]

variable [FiniteDimensional ℝ F]

private theorem diff (x : E) :
    spectralProjection A (Set.Ioi 0) (R x) - R (spectralProjection A (Set.Iio 0) x) =
      j ((spectralProjection B (Set.Ioi 0) - spectralProjection B (Set.Iio 0)) (t x)) := by
  classical
  induction x using g.induction with
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]
    abel
  | tangential r y ha hb =>
    simp only [g.reflect, g.tan, sub_apply, map_sub,
      spectralProjection_eigen g.symmA ha, spectralProjection_eigen g.symmB hb]
    split_ifs <;> simp [g.reflect]
  | other r x ha hb hr =>
    simp only [sub_apply, spectralProjection_eigen g.symmA ha,
      spectralProjection_eigen g.symmA hr, spectralProjection_eigen g.symmB hb]
    by_cases e : r < 0 <;> simp [e]

private theorem same_sign (s : Set ℝ) (hs : ∀ r ∈ s, -r ∉ s) (x : E) :
    spectralProjection A s (R (spectralProjection A s x)) = j (spectralProjection B s (t x)) := by
  classical
  induction x using g.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tangential r y ha hb =>
    rw [g.tan, spectralProjection_eigen g.symmA ha, spectralProjection_eigen g.symmB hb]
    split
    · rw [g.reflect, spectralProjection_eigen g.symmA ha, ite_eq_left (by assumption)]
    · simp only [map_zero]
  | other r x ha hb hr =>
    have h0 : 0 ∉ s := fun h => hs 0 h (by simpa using h)
    rw [spectralProjection_eigen g.symmA ha, spectralProjection_eigen g.symmB hb, ite_eq_right h0, map_zero]
    split
    · rw [spectralProjection_eigen g.symmA hr, ite_eq_right (hs r (by assumption))]
    · simp only [map_zero]

end HodgeData

end Hodge

private theorem hodge (t k) : HodgeData (hessianBlock t k) (TorusCap.hessianBlock t k)
    (CoefficientPair.map tanL) (CoefficientPair.map ofTan) (CoefficientPair.map reflect) where
  symmA := hessianBlock_symm t k
  symmB := TorusCap.FourierIdentities.hessianBlock_symm t k
  tan := pair_tan_ofTan
  reflect := pair_reflect_ofTan
  project x := by rw [tan_hessianBlock, map_sub, TorusCap.FourierIdentities.hessianBlock_grad, sub_zero]
  lift y := by rw [hessianBlock_ofTan, TorusCap.FourierIdentities.div_hessianBlock, map_zero, zero_add]
  anticomm x hx := pair_ext (by simp [normal_hessianBlock]) (by simp [tan_hessianBlock, hx])

public theorem sp_zero_reflect (t k x) :
    spectralProjection (hessianBlock t k) {0} (CoefficientPair.map reflect x) =
      CoefficientPair.map reflect (spectralProjection (hessianBlock t k) {0} x) :=
  (hodge t k).zero_reflect x

public theorem sp_reflect_diff (t k x) :
    spectralProjection (hessianBlock t k) (Set.Ioi 0) (CoefficientPair.map reflect x) -
      CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Iio 0) x) =
    CoefficientPair.map ofTan ((spectralProjection (TorusCap.hessianBlock t k) (Set.Ioi 0) -
      spectralProjection (TorusCap.hessianBlock t k) (Set.Iio 0)) (CoefficientPair.map tanL x)) :=
  (hodge t k).diff x

public theorem sp_reflect_pos (t k x) :
    spectralProjection (hessianBlock t k) (Set.Ioi 0)
      (CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Ioi 0) x)) =
    CoefficientPair.map ofTan (spectralProjection (TorusCap.hessianBlock t k) (Set.Ioi 0) (CoefficientPair.map tanL x)) :=
  (hodge t k).same_sign (Set.Ioi 0) (fun _ hr => not_lt.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hr).le)) x

public theorem sp_reflect_neg (t k x) :
    spectralProjection (hessianBlock t k) (Set.Iio 0)
      (CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Iio 0) x)) =
    CoefficientPair.map ofTan (spectralProjection (TorusCap.hessianBlock t k) (Set.Iio 0) (CoefficientPair.map tanL x)) :=
  (hodge t k).same_sign (Set.Iio 0) (fun _ hr => not_lt.mpr (neg_nonneg.mpr (Set.mem_Iio.mp hr).le)) x

end BoundaryFiber.HodgeIdentities
end Yamabe.TorusCap

end
end OAI

namespace OAI

/-! Block formulas and finite-dimensional Hodge identities. -/

public section
namespace Yamabe.TorusCap
open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)
open scoped RealInnerProductSpace
set_option maxSynthPendingDepth 8

/-! ## Symbol algebra -/

namespace BoundaryFiber

theorem normal_hessianBlock (t) (k) (x) :
    CoefficientPair.map normalL (hessianBlock t k x) = divBlock t k (CoefficientPair.map tanL x) :=
  HodgeIdentities.normal_hessianBlock t k x

theorem tan_hessianBlock (t) (k) (x) :
    CoefficientPair.map tanL (hessianBlock t k x) =
      TorusCap.hessianBlock t k (CoefficientPair.map tanL x) - gradBlock t k (CoefficientPair.map normalL x) :=
  HodgeIdentities.tan_hessianBlock t k x

theorem hessianBlock_ofTan (t) (k) (x) :
    hessianBlock t k (CoefficientPair.map ofTan x) =
      CoefficientPair.map ofNormal (divBlock t k x) + CoefficientPair.map ofTan (TorusCap.hessianBlock t k x) :=
  HodgeIdentities.hessianBlock_ofTan t k x

theorem hessianBlock_ofNormal (t) (k) (x) :
    hessianBlock t k (CoefficientPair.map ofNormal x) = -CoefficientPair.map ofTan (gradBlock t k x) :=
  HodgeIdentities.hessianBlock_ofNormal t k x

theorem hessianBlock_symm (t) (k) : (hessianBlock t k).toLinearMap.IsSymmetric :=
  HodgeIdentities.hessianBlock_symm t k

theorem hessianBlock_zero_iff (t) (k) (x) :
    hessianBlock t k x = 0 ↔ ∀ i, nablaBlock t k i x = 0 :=
  HodgeIdentities.hessianBlock_zero_iff t k x

theorem hessianBlock_ofTan_zero_iff (t) (k) (x) :
    hessianBlock t k (CoefficientPair.map ofTan x) = 0 ↔ ∀ i, TorusCap.nablaBlock t k i x = 0 :=
  HodgeIdentities.hessianBlock_ofTan_zero_iff t k x

theorem hessianBlock_lowMode (t) (k) (r) {x} (hx : hessianBlock r k x = 0) :
    hessianBlock r k (hessianBlock t k x) = 0 :=
  HodgeIdentities.hessianBlock_lowMode t k r hx

theorem ofTan_lowMode (t) (k) {x} (hx : hessianBlock t k x = 0) :
    hessianBlock t k (CoefficientPair.map ofTan (CoefficientPair.map tanL x)) = 0 :=
  HodgeIdentities.ofTan_lowMode t k hx

theorem hessianBlock_swap (t) (k) (x) :
    hessianBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (hessianBlock t k x) :=
  HodgeIdentities.hessianBlock_swap t k x

theorem hessianBlock_add (t r : TorusAngles) (k) :
    hessianBlock (t + r) k = hessianBlock t k + CoefficientPair.map (potential r) :=
  HodgeIdentities.hessianBlock_add t r k

theorem hessianBlock_sq_origin (k) (x) :
    hessianBlock 0 k (hessianBlock 0 k x) = (mu k ^ 2 - 1) • x :=
  HodgeIdentities.hessianBlock_sq_origin k x

theorem hessianBlock_origin (k) (x) :
    hessianBlock 0 k x = ∑ i, freq k (Hexagonal.e i) • CoefficientPair.map (sym i) (CoefficientPair.J x) :=
  HodgeIdentities.hessianBlock_origin k x

end BoundaryFiber

theorem hessianBlock_symm (t) (k) : (hessianBlock t k).toLinearMap.IsSymmetric :=
  FourierIdentities.hessianBlock_symm t k

theorem hessianBlock_swap (t) (k) (x) :
    hessianBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (hessianBlock t k x) :=
  FourierIdentities.hessianBlock_swap t k x

theorem divBlock_swap (t) (k) (x) :
    divBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (divBlock t k x) :=
  FourierIdentities.divBlock_swap t k x

theorem gradBlock_swap (t) (k) (x) :
    gradBlock t (-k) (CoefficientPair.swap x) = CoefficientPair.swap (gradBlock t k x) :=
  FourierIdentities.gradBlock_swap t k x

theorem hessianBlock_add (t r : TorusAngles) (k) :
    hessianBlock (t + r) k = hessianBlock t k + CoefficientPair.map (tangentialPotential r) :=
  FourierIdentities.hessianBlock_add t r k

theorem div_hessianBlock (t) (k) (x) : divBlock t k (hessianBlock t k x) = 0 :=
  FourierIdentities.div_hessianBlock t k x

theorem hessianBlock_grad (t) (k) (x) : hessianBlock t k (gradBlock t k x) = 0 :=
  FourierIdentities.hessianBlock_grad t k x

theorem inner_divBlock (t) (k) (x) (y) :
    ⟪divBlock t k x, y⟫ = -⟪x, gradBlock t k y⟫ :=
  FourierIdentities.inner_divBlock t k x y

theorem block_bounds (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : TorusAngles, ‖t‖ ≤ M → ∀ k,
      ‖hessianBlock t k‖ ≤ C * (1 + ‖k‖) ∧
      ‖divBlock t k‖ ≤ C * (1 + ‖k‖) ∧
      ∀ x, (1 + ‖k‖) * ‖x‖ ≤ C * (‖hessianBlock t k x‖ + ‖divBlock t k x‖ + ‖x‖) :=
  FourierIdentities.block_bounds M

/-! ## Fourier identities -/

theorem cfPair_nablaTangentialFiber {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t) (i) (k) :
    cfPair (nablaTangentialFiber t i u) k = nablaBlock t k i (cfPair u k) :=
  FourierIdentities.cfPair_nablaTangentialFiber hu t i k

theorem cfPair_boundaryHessian {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t) (k) :
    cfPair (boundaryHessian t u) k = hessianBlock t k (cfPair u k) :=
  FourierIdentities.cfPair_boundaryHessian hu t k

theorem cfPair_boundaryDiv {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) (t) (k) :
    cfPair (boundaryDiv t u) k = divBlock t k (cfPair u k) :=
  FourierIdentities.cfPair_boundaryDiv hu t k

namespace BoundaryFiber

theorem cfPair_nabla {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t) (i) (k) :
    cfPair (nabla t i u) k = nablaBlock t k i (cfPair u k) :=
  HodgeIdentities.cfPair_nabla hu t i k

theorem cfPair_boundaryHessian {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t) (k) :
    cfPair (boundaryHessian t u) k = hessianBlock t k (cfPair u k) :=
  HodgeIdentities.cfPair_boundaryHessian hu t k

theorem continuous_boundaryHessian {u : Tor3 → BoundaryFiber} (hu : Smooth 1 u) (t) :
    Continuous (boundaryHessian t u) :=
  HodgeIdentities.continuous_boundaryHessian hu t

end BoundaryFiber

namespace TangentialTrace

theorem cfPair_eq_block (u : TangentialTrace) (k) : cfPair u k = block k u :=
  FourierCoordinates.cfPair_eq_block u k

theorem ext_block {u v : TangentialTrace} (h : ∀ k, block k u = block k v) : u = v :=
  FourierCoordinates.ext_block h

theorem block_grad (t) (k) (ξ) :
    block k (grad t ξ) = gradBlock t k (Modes.block k ξ) :=
  FourierCoordinates.block_grad t k ξ

end TangentialTrace

namespace FullTrace

theorem block_tan (k) (u) :
    TangentialTrace.block k (tan u) = CoefficientPair.map BoundaryFiber.tanL (Modes.block k u) :=
  FourierCoordinates.block_tan k u

theorem block_ofTan (k) (u) :
    Modes.block k (ofTan u) = CoefficientPair.map BoundaryFiber.ofTan (TangentialTrace.block k u) :=
  FourierCoordinates.block_ofTan k u

theorem block_reflect (k) (u) :
    Modes.block k (reflect u) = CoefficientPair.map BoundaryFiber.reflect (Modes.block k u) :=
  FourierCoordinates.block_reflect k u

end FullTrace

/-! ## Finite-dimensional Hodge identities -/

namespace BoundaryFiber

theorem sp_zero_reflect (t) (k) (x) :
    spectralProjection (hessianBlock t k) {0} (CoefficientPair.map reflect x) =
      CoefficientPair.map reflect (spectralProjection (hessianBlock t k) {0} x) :=
  HodgeIdentities.sp_zero_reflect t k x

theorem sp_reflect_diff (t) (k) (x) :
    spectralProjection (hessianBlock t k) (Set.Ioi 0) (CoefficientPair.map reflect x) -
      CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Iio 0) x) =
    CoefficientPair.map ofTan ((spectralProjection (TorusCap.hessianBlock t k) (Set.Ioi 0) -
      spectralProjection (TorusCap.hessianBlock t k) (Set.Iio 0)) (CoefficientPair.map tanL x)) :=
  HodgeIdentities.sp_reflect_diff t k x

theorem sp_reflect_pos (t) (k) (x) :
    spectralProjection (hessianBlock t k) (Set.Ioi 0)
      (CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Ioi 0) x)) =
    CoefficientPair.map ofTan (spectralProjection (TorusCap.hessianBlock t k) (Set.Ioi 0) (CoefficientPair.map tanL x)) :=
  HodgeIdentities.sp_reflect_pos t k x

theorem sp_reflect_neg (t) (k) (x) :
    spectralProjection (hessianBlock t k) (Set.Iio 0)
      (CoefficientPair.map reflect (spectralProjection (hessianBlock t k) (Set.Iio 0) x)) =
    CoefficientPair.map ofTan (spectralProjection (TorusCap.hessianBlock t k) (Set.Iio 0) (CoefficientPair.map tanL x)) :=
  HodgeIdentities.sp_reflect_neg t k x

end BoundaryFiber

end Yamabe.TorusCap

end

end OAI
