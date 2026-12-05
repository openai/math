module
public import OAI.Yamabe.TorusCap.Boundary.GaugeOn
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.NormedInstances.Basic
import OAI.Yamabe.Monopole.SpinorGaugeLie
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Lie.LogDerivative
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Matrix formulas

Purely pointwise identities in the matter representation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open Yamabe Manifolds Monopole Boundary.Collar
open scoped Yamabe.NormedInstances

abbrev Mat := Spinor →L[ℝ] Spinor

abbrev rep (g : GaugeGroup) : Mat :=
  (Spinor.gauge g).toContinuousLinearMap

theorem rep_one : rep 1 = 1 := by unfold rep; rw [map_one]; rfl

theorem rep_mul (g h : GaugeGroup) : rep (g*h) = rep g * rep h := by
  unfold rep; rw [map_mul]; rfl

theorem rep_cancel (g : GaugeGroup) {A B : Mat} (h : A * rep g = B * rep g) : A = B := by
  have := congrArg (· * rep g⁻¹) h
  rwa [mul_assoc, mul_assoc, ← rep_mul, mul_inv_cancel, rep_one, mul_one, mul_one] at this

theorem smooth_rep : Smooth ⊤ rep := smooth_cle_iff.mp Spinor.gauge.smooth

theorem act_injective : Function.Injective Spinor.act :=
  Spinor.act_injective

theorem act_split : ∃ P : Mat →L[ℝ] GaugeAlgebra, ∀ x, P (Spinor.act x) = x := by
  obtain ⟨P, h⟩ := Spinor.act.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr act_injective)
  exact ⟨P.toContinuousLinearMap, fun x => DFunLike.congr_fun h x⟩

theorem rep_deriv (x : GaugeAlgebra) :
    HasDerivAt (fun s : ℝ => rep (Lie.exp GaugeGroup (s • x))) (Spinor.act x) 0 := by
  rw [← Spinor.dLie_gauge]
  exact Spinor.gauge.hasDerivAt_expGL x

theorem act_Ad (g : GaugeGroup) (x : GaugeAlgebra) :
    Spinor.act (Lie.Ad GaugeGroup g x) * rep g = rep g * Spinor.act x := by
  have h (s : ℝ) : rep (Lie.exp GaugeGroup (s • Lie.Ad GaugeGroup g x)) * rep g =
      rep g * rep (Lie.exp GaugeGroup (s • x)) := by
    rw [← map_smul, Lie.exp_Ad, ← rep_mul, inv_mul_cancel_right, rep_mul]
  have d := (rep_deriv (Lie.Ad GaugeGroup g x)).mul_const (rep g)
  simp_rw [h] at d
  exact d.unique ((rep_deriv x).const_mul _)

theorem act_ad (x y : GaugeAlgebra) :
    Spinor.act (Lie.ad GaugeGroup x y) = Spinor.act x * Spinor.act y - Spinor.act y * Spinor.act x := by
  have h := (Lie.Ad GaugeGroup).dLie_link₂ Spinor.gauge Spinor.gauge Spinor.act
    (fun g x u => DFunLike.congr_fun (act_Ad g x) u) x y
  rw [Spinor.dLie_gauge, Lie.dLie_Ad_eq_ad] at h
  exact ContinuousLinearMap.ext fun v => eq_sub_of_add_eq (h v).symm

open scoped LieCharts

private theorem diff_rep (g : GaugeGroup) :
    diff rep g = ContinuousLinearMap.mul ℝ Mat (rep g) ∘L Spinor.act := by
  rw [Lie.diff_eq]
  simp_rw [rep_mul]
  rw [← Spinor.dLie_gauge]
  exact ((ContinuousLinearMap.mul ℝ Mat (rep g)).hasFDerivAt.comp 0
    Spinor.gauge.hasFDerivAt_expGL).fderiv

theorem sliceDerivative_rep {g : Tor3 → GaugeGroup} (hg : Smooth 1 g) (y : Tor3) (i : Fin 3) :
    sliceDerivative i (rep ∘ g) y = rep (g y) * Spinor.act (Lie.logDerivative g y (Hexagonal.e i)) := by
  rw [sliceDerivative, diff_comp ((smooth_rep.of_le le_top).smoothAt) hg.smoothAt, diff_rep]
  rfl

/-- Matrix formula for shift. -/
theorem act_shift {g : Tor3 → GaugeGroup} (hg : Smooth 1 g) (y : Tor3) (i : Fin 3) :
    Spinor.act (Lie.logDerivative (fun z => (g z)⁻¹) y (Hexagonal.e i)) =
      rep (g y) * sliceDerivative i (fun z => rep ((g z)⁻¹)) y := by
  change _ = _ * sliceDerivative i (rep ∘ fun z => (g z)⁻¹) y
  rw [sliceDerivative_rep hg.ginv, ← mul_assoc, ← rep_mul, mul_inv_cancel, rep_one, one_mul]

theorem mat_connection {g : Tor3 → GaugeGroup} (hg : Smooth 1 g) (u : Tor3 → TangentialFiber)
    (y) (i) :
    Spinor.act ((onGauge g u y).connection i) * rep (g y) =
      rep (g y) * Spinor.act ((u y).connection i) - sliceDerivative i (rep ∘ g) y := by
  rw [onGauge_a, map_add, add_mul, act_Ad, Lie.logDerivative_inv_apply hg.smoothAt, map_neg, neg_mul,
    act_Ad, sliceDerivative_rep hg, sub_eq_add_neg]

end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
