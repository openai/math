module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# Interface: étale purity mod ℓ, weak form

Upstream dependency of `Finiteness`.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
open Et

class Purity : Prop where
  pure {k : Type} [Field k] [IsAlgClosed k]
    {X Z U : Scheme.{0}} [CompactSpace X]
    (f : X ⟶ Sp k) [IsSeparated f]
    (r c : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (r+c) f]
    (z : Z ⟶ X) [IsClosedImmersion z]
    [SmoothOfRelativeDimension r (z ≫ f)]
    (j : U ⟶ X) [IsOpenImmersion j]
    (h : Set.range j = (Set.range z)ᶜ)
    {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (i : ℤ) :
    Nonempty ((Cx.fiber (Et.pull (ZMod l) j)).H i ≃+
      Et.cohom (ZMod l) Z (i - 2*c))

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
