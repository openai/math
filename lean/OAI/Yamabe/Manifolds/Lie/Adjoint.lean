module
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative

namespace OAI

/-!
# Adjoint representation

The smooth adjoint action (`Lie.Ad`) and the infinitesimal Lie bracket
(`Lie.ad`). See also `OAI.Yamabe.Manifolds.Lie.Bracket`.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Set Filter Topology
open scoped Yamabe.NormedInstances

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

open Lie

/-- Smooth dependence of differentials. -/
theorem SmoothGroupHom.smoothAt_dLie {X : Type*} [TopologicalSpace X] [Space X] {n m : ℕ∞}
    (p : X → G →G H) {x : X} (hp : SmoothAt n (fun z : X × G ↦ p z.1 z.2) (x, 1))
    (hm : m + 1 ≤ n) :
    SmoothAt m (fun y ↦ (p y).dLie) x := by
  have h : SmoothAt n (fun z : X × Lie G ↦ p z.1 (exp G z.2)) (x, 0) := by
    apply SmoothAt.comp (g := fun z : X × G ↦ p z.1 z.2)
      (f := fun z : X × Lie G ↦ (z.1, exp G z.2))
    · simpa only [exp_zero]
    · exact SmoothWithin.prodMk smooth_fst.smoothWithin (SmoothWithin.lie_exp _ smooth_snd.smoothWithin)
  have h' : SmoothAt n (fun z : X × Lie G ↦ log H (p z.1 (exp G z.2))) (x, 0) :=
    SmoothWithin.lie_log h (by simp)
  exact (h'.fderiv_right hm).comp (f := fun y ↦ (y, 0)) (smooth_id.prodMk smooth_const).smoothAt

namespace Lie

theorem dLie_conj_cancel {g h : G} (hgh : g * h = 1) (x : Lie G) :
    (SmoothGroupHom.conj g).dLie ((SmoothGroupHom.conj h).dLie x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← SmoothGroupHom.dLie_comp, ← SmoothGroupHom.conj_mul,
    hgh, SmoothGroupHom.conj_one, SmoothGroupHom.dLie_id]
  rfl

variable (G)

/-- Adjoint action by linear isomorphisms. -/
def Ad : G →G (Lie G ≃L[ℝ] Lie G) where
  toFun g :=
    .equivOfInverse (SmoothGroupHom.conj g).dLie (SmoothGroupHom.conj g⁻¹).dLie
      (dLie_conj_cancel (inv_mul_cancel _))
      (dLie_conj_cancel (mul_inv_cancel _))
  map_one' := by
    ext x
    change (SmoothGroupHom.conj 1).dLie x = x
    rw [SmoothGroupHom.conj_one, SmoothGroupHom.dLie_id]
    rfl
  map_mul' g h := by
    ext x
    change (SmoothGroupHom.conj (g * h)).dLie x =
      (SmoothGroupHom.conj g).dLie ((SmoothGroupHom.conj h).dLie x)
    rw [SmoothGroupHom.conj_mul, SmoothGroupHom.dLie_comp]
    rfl
  smooth' g := by
    apply smoothWithin_cle_iff.mpr
    exact SmoothGroupHom.smoothAt_dLie SmoothGroupHom.conj ((smooth_fst.gmul smooth_snd).gmul smooth_fst.ginv).smoothAt le_top

theorem exp_Ad (g : G) (x : Lie G) :
    exp G (Ad G g x) = g * exp G x * g⁻¹ :=
  ((SmoothGroupHom.conj g).map_exp x).symm

theorem Ad_one_apply (x : Lie G) : Ad G 1 x = x := by rw [map_one]; rfl

theorem Ad_mul_apply (g h : G) (x : Lie G) :
    Ad G (g * h) x = Ad G g (Ad G h x) := by rw [map_mul]; rfl

theorem Ad_inv (g : G) : Ad G g⁻¹ = (Ad G g).symm := map_inv _ _

/-- The Lie bracket, defined by differentiating the adjoint action. -/
def ad : Lie G →L[ℝ] Lie G →L[ℝ] Lie G := (Ad G).dLie

theorem dLie_Ad_eq_ad : (Ad G).dLie = ad G := rfl

end Lie

namespace SmoothGroupHom

theorem dLie_conj (g : G) : (conj g).dLie = (Ad G g).toContinuousLinearMap := rfl

theorem dLie_Ad (p : G →G H) (g : G) (x : Lie G) :
    p.dLie (Ad G g x) = Ad H (p g) (p.dLie x) := by
  have hm : p.comp (conj g) = (conj (p g)).comp p := by ext; simp
  have hd := congrArg dLie hm
  rw [dLie_comp, dLie_comp] at hd
  exact DFunLike.congr_fun hd x

end SmoothGroupHom
end Yamabe.Manifolds

end

end

end OAI
