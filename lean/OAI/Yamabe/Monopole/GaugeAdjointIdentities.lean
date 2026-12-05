module

public import OAI.Yamabe.Monopole.GaugeAd
public import OAI.Yamabe.Monopole.QuaternionAd

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

/-! Factor formulas and orthogonality of the gauge adjoint representation. -/

open Manifolds
open scoped RealInnerProductSpace

namespace Sp1

open scoped Quaternion

private theorem lieAd_apply (g : Sp1) (x : ImaginaryQuaternion) : Lie.Ad Sp1 g x = ad g x := by
  suffices h : (SmoothGroupHom.conj g).dLie =
      (ad g).toContinuousLinearEquiv.toContinuousLinearMap by
    exact DFunLike.congr_fun h x
  apply SmoothGroupHom.dLie_unique
  intro y
  rw [SmoothGroupHom.conj_apply, lie_exp]
  change g * exp y * g⁻¹ = exp (ad g y)
  apply ext
  rw [coe_mul, coe_mul, coe_exp, coe_exp, quat_ad, coe_inv]
  let u : ℍˣ := ⟨g, star (g : ℍ), mul_star g, star_mul_self g⟩
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  exact (NormedSpace.exp_units_conj u (ImaginaryQuaternion.quat y)).symm

end Sp1

namespace CoveringGaugeGroup

variable (g : CoveringGaugeGroup)

@[simp] theorem pr_ad (i : Fin 3) (x : GaugeAlgebra) :
    GaugeAlgebra.pr i (ad g x) = Sp1.ad (pr i g) (GaugeAlgebra.pr i x) := by
  have h := (prG i).dLie_Ad g x
  rw [dLie_prG, prG_apply, Sp1.lieAd_apply] at h
  exact h

@[simp] theorem last_ad (x : GaugeAlgebra) :
    GaugeAlgebra.last (ad g x) = GaugeAlgebra.last x := by
  have h := lastG.dLie_Ad g x
  rw [dLie_lastG, lastG_apply] at h
  have hc : SmoothGroupHom.conj (last g) = SmoothGroupHom.id Circle := by
    ext z : 1
    rw [SmoothGroupHom.conj_apply, mul_comm (last g), mul_inv_cancel_right, SmoothGroupHom.id_apply]
  refine h.trans ?_
  change (SmoothGroupHom.conj (last g)).dLie _ = _
  rw [hc, SmoothGroupHom.dLie_id]
  rfl

@[simp] theorem inner_ad (x y : GaugeAlgebra) :
    ⟪ad g x, ad g y⟫ = ⟪x, y⟫ := by
  rw [GaugeAlgebra.inner_factors, GaugeAlgebra.inner_factors x]
  simp only [pr_ad, last_ad, LinearIsometryEquiv.inner_map_map]

@[simp] theorem norm_ad (x : GaugeAlgebra) : ‖ad g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_ad, ← norm_eq_sqrt_real_inner]

theorem node_ad (i : Node) (x : GaugeAlgebra) :
    GaugeAlgebra.node i (ad g x) = ad g (GaugeAlgebra.node i x) := by
  apply GaugeAlgebra.ext_pr
  · intro j; by_cases h : some j = i <;> simp [h]
  · simp

theorem ad_incl_vec (i : Fin 3) (x : ImaginaryQuaternion) :
    ad g (GaugeAlgebra.incl i x) = GaugeAlgebra.incl i (Sp1.ad (pr i g) x) := by
  apply GaugeAlgebra.ext_pr
  · intro j; by_cases h : j = i <;> simp [h]
  · simp

@[simp] theorem ad_circle_vec (x : ℝ) : ad g (GaugeAlgebra.circle x) = GaugeAlgebra.circle x := by
  apply GaugeAlgebra.ext_pr <;> simp

@[simp] theorem ad_circle (c : Circle) : ad (circle c) = 1 := by
  refine DFunLike.ext _ _ fun x => ?_
  change ad (circle c) x = x
  apply GaugeAlgebra.ext_pr
  · intro j
    rw [pr_ad, pr_circle, map_one]
    rfl
  · simp

end CoveringGaugeGroup

end Yamabe.Monopole

end

end

end OAI
