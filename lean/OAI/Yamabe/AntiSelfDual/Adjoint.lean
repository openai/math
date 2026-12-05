module

public import OAI.Yamabe.AntiSelfDual.Representations
import OAI.Yamabe.AntiSelfDual.Algebra

namespace OAI

set_option autoImplicit false
public section
namespace Yamabe.AntiSelfDual.OperatorIdentities
open Monopole Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))
variable (g : Gram W) (hg : IsGram g) (hρ : ∀ k x y, g (ρ k x) (ρ k y) = g x y)
include hg hρ

theorem block_adj :
    Dirac.AdjointSymbols (SO4.gl.comp r) (sourceRepresentation r ρ) (targetRepresentation r ρ) symbol dual (sourceGram g) (targetGram g) where
  orth := orth r
  equiv := symbol_equiv r ρ
  sym' := {
    orth := orth r
    equiv k := dual_arrow _ _ (orth r k) _ (symbol_equiv r ρ k)
  }
  gram := isGram_sourceGram hg
  gram' := isGram_targetGram hg
  iso k := iso_source _ _ (orth r k) g (hρ k)
  iso' k := iso_target _ _ (orth r k) _ (symbol_equiv r ρ k) g (hρ k)
  skew := skew_symbol g

theorem grad_adj :
    Dirac.AdjointSymbols (SO4.gl.comp r) ρ (sourceRepresentation r ρ) grad div g (sourceGram g) where
  orth := orth r
  equiv k := grad_arrow _ _ (orth r k)
  sym' := {
    orth := orth r
    equiv _ := div_arrow _ _
  }
  gram := hg
  gram' := isGram_sourceGram hg
  iso := hρ
  iso' k := iso_source _ _ (orth r k) g (hρ k)
  skew := skew_grad g

end Yamabe.AntiSelfDual.OperatorIdentities

end
end OAI

namespace OAI

set_option autoImplicit false
public section

namespace Yamabe.AntiSelfDual
open Monopole Manifolds

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

omit [FiniteDimensional ℝ W] in
theorem block_adj (g : Gram W) (hg : IsGram g)
    (hρ : ∀ k x y, g (ρ k x) (ρ k y) = g x y) :
    Dirac.AdjointSymbols (SO4.gl.comp r) (sourceRepresentation r ρ) (targetRepresentation r ρ) symbol dual (sourceGram g) (targetGram g) :=
  OperatorIdentities.block_adj r ρ g hg hρ

omit [FiniteDimensional ℝ W] in
theorem grad_adj (g : Gram W) (hg : IsGram g)
    (hρ : ∀ k x y, g (ρ k x) (ρ k y) = g x y) :
    Dirac.AdjointSymbols (SO4.gl.comp r) ρ (sourceRepresentation r ρ) grad div g (sourceGram g) :=
  OperatorIdentities.grad_adj r ρ g hg hρ

end Yamabe.AntiSelfDual

end

end OAI
