module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Level
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
public import Mathlib.Topology.Covering.Basic

/-!
# Two corroborations for the slice model theorem
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

class ModelIdentification : Prop where
  coordinate (S : Var) (x : pts S) {ι : Type} [Finite ι] (y : pts S → ι → ℂ) :
    LocalCoord x y ↔
    (y x = 0 ∧ ∃ (U : S.X.Opens), x.1.support ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(ι; Sp qbar),
        Etale a ∧ a ≫ 𝔸(ι; Sp qbar) ↘ Sp qbar = U.ι ≫ S.π ∧
        ∀ᶠ t in 𝓝 x, ∃ z, U.ι.pt z = t.1 ∧ y t = AffineSpace.ptCoord (a.pt z))
  quotient {g : ℕ} (D : Loc g) (Γ : Level D)
    (hne : (loc D).Nonempty) (hΓ : GoodLevel D Γ)
    {S : Var} {u : _} (hu : Model D Γ S u) :
    IsIntegral S.X ∧ IsCoveringMap u ∧
    ∃ e : Quotient (MulAction.orbitRel Γ (Dom D)) ≃ₜ pts S, e ∘ Quotient.mk _ = u
