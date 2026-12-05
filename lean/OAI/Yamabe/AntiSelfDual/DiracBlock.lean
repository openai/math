module

public import OAI.Yamabe.AntiSelfDual.Adjoint

namespace OAI

/-!
# Augmented anti-self-dual operator as a Dirac block

We use the one-form and self-dual representations induced from a rotation
and a twisting representation, with the induced fiber metrics.
-/

set_option autoImplicit false
public noncomputable section

namespace Yamabe.AntiSelfDual
open Monopole Manifolds

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

/-- Augmented anti-self-dual block (self-dual differential and divergence). -/
abbrev block (g : Gram W) (hg : IsGram g)
    (hρ : ∀ k x y, g (ρ k x) (ρ k y) = g x y) :
    Dirac.CliffordPair (SO4.gl.comp r) (Source W) (Target W) where
  ρ := sourceRepresentation r ρ
  τ := targetRepresentation r ρ
  σ := symbol
  ς := dual
  g := sourceGram g
  h := targetGram g
  adj := block_adj r ρ g hg hρ
  cliff := dual_symbol
  cliff' := symbol_dual

/-- Negative gradient and its formal adjoint, divergence. -/
abbrev gradBlock (g : Gram W) (hg : IsGram g)
    (hρ : ∀ k x y, g (ρ k x) (ρ k y) = g x y) :
    Dirac.CliffordAction (SO4.gl.comp r) W (Source W) where
  ρ := ρ
  τ := sourceRepresentation r ρ
  σ := grad
  ς := div
  g := g
  h := sourceGram g
  adj := grad_adj r ρ g hg hρ
  cliff := div_grad

end Yamabe.AntiSelfDual

end

end OAI
