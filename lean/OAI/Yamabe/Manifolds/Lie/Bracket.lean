module
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Lie bracket identities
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

theorem SmoothGroupHom.dLie_ad (p : G →G H) (x y : Lie G) :
    p.dLie (ad G x y) = ad H (p.dLie x) (p.dLie y) := by
  have h := ((Ad G).dLie_link ((Ad H).comp p) p.dLie p.dLie_Ad x y).symm
  rw [dLie_comp] at h
  exact h

namespace Lie

variable (G)

theorem Ad_ad (g : G) (x y : Lie G) :
    Ad G g (ad G x y) = ad G (Ad G g x) (Ad G g y) :=
  (SmoothGroupHom.conj g).dLie_ad x y

theorem Ad_fix_iff (g : G) (x : Lie G) :
    Ad G g x = x ↔ ∀ t : ℝ, Commute g (exp G (t • x)) := by
  constructor
  · intro h t
    rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, ← exp_Ad, map_smul, h]
  · intro h
    apply exp_smul_inj
    intro t
    rw [← map_smul, exp_Ad, (h t).eq, mul_inv_cancel_right]

theorem Ad_exp_smul_self (x : Lie G) (t : ℝ) :
    Ad G (exp G (t • x)) x = x := by
  apply (Ad_fix_iff ..).mpr
  intro s
  rw [Commute, SemiconjBy, ← exp_add_smul, ← exp_add_smul, add_comm]

theorem ad_zero_of_fixed (x y : Lie G) (h : ∀ t : ℝ, Ad G (exp G (t • x)) y = y) :
    ad G x y = 0 := by
  have hd := (Ad G).hasDerivAt_expGL_apply x y
  simp_rw [h] at hd
  exact hd.unique (hasDerivAt_const ..)

@[simp]
theorem ad_self (x : Lie G) : ad G x x = 0 :=
  ad_zero_of_fixed _ _ _ (Ad_exp_smul_self G x)

theorem ad_skew (x y : Lie G) : ad G x y = - ad G y x := by
  rw [eq_neg_iff_add_eq_zero]
  have h := ad_self G (x + y)
  rw [map_add (ad G), add_apply, map_add, map_add, ad_self, ad_self, zero_add, add_zero] at h
  exact h

/-- Jacobi identity. -/
theorem ad_ad (x y z : Lie G) :
    ad G x (ad G y z) = ad G (ad G x y) z + ad G y (ad G x z) :=
  (Ad G).dLie_link₂ (Ad G) (Ad G) (ad G) (fun g x y ↦ (Ad_ad G g x y).symm) x y z

open scoped IsMulCommutative in
theorem Ad_eq_of_commutative [IsMulCommutative G] (g : G) (x : Lie G) : Ad G g x = x :=
  (Ad_fix_iff ..).mpr fun _ ↦ Commute.all ..

theorem ad_eq_zero [IsMulCommutative G] (x y : Lie G) : ad G x y = 0 :=
  ad_zero_of_fixed _ _ _ fun _ ↦ Ad_eq_of_commutative ..

end Lie
end Yamabe.Manifolds

end

end

end OAI
