module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness

/-! Uniform upper cohomological bound on smooth schemes. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

class Uniform : Prop where
  smooth {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Sp k) [IsSFT f] [Smooth f] :
    ∃ b : ℤ, ∀ i > b, ∀ l : ℕ, [Fact l.Prime] → (l : k) ≠ 0 →
      ∀ a : ℕ, Subsingleton (Et.cohom (ZMod (l^a)) X i)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
