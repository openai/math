module

public import OAI.Yamabe.AntiSelfDual.DiracBlock
public import OAI.Yamabe.Dirac.LeviCivitaDef
import OAI.Yamabe.AntiSelfDual.Plane

namespace OAI

set_option autoImplicit false
public section
namespace Yamabe.AntiSelfDual
open Monopole Manifolds Curvature
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

open scoped RealInnerProductSpace

theorem rTerm_round (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))
    (F : Alternating E4 (Lie K) 2)
    (hr : ∀ v w z, (SO4.gl.comp r).dLie (F ![v,w]) z =
      ⟪w,z⟫ • v - ⟪v,z⟫ • w)
    (hρ : ∀ v w, ρ.dLie (F ![v,w]) = 0) :
    (∀ a, Dirac.curvatureTerm symbol dual (sourceRepresentation r ρ).dLie F a = (3:ℝ) • a) ∧
    (∀ b, Dirac.curvatureTerm dual symbol (targetRepresentation r ρ).dLie F b = ((4:ℝ) • b.1, 0)) := by
  let X (i j : Fin 4) := F ![E4.basis i, E4.basis j]
  have hp (i j : Fin 4) :
      Plane i j (roundK i j) 0 ((sourceRepresentation r ρ).dLie (X i j)) ((targetRepresentation r ρ).dLie (X i j)) := by
    refine plane_flat r ρ (X i j) i j (roundK i j) ?_ ?_ (hρ _ _)
    · simp [roundK]
    · intro z
      unfold X
      rw [hr]
      obtain rfl | h := eq_or_ne i j
      · simp
      · simp [roundK, h]
  constructor
  · intro a
    rw [Dirac.curvatureTerm_apply E4.basis, ← one_div]
    exact round_source hp a
  · intro b
    rw [Dirac.curvatureTerm_apply E4.basis, ← one_div]
    refine (round_target hp b).trans ?_
    exact Prod.ext rfl (smul_zero _)

end Yamabe.AntiSelfDual

end
end OAI
