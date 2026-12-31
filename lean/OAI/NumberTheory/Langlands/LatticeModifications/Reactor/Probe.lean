module

public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Disc
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false

open Legation Tender Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {M E : WireSys B.N}

/-- Test that for each twirl *some* ordinary unary winner is nearly invariant
(at fixed fractional resolution in its own rank units, frequently in the ultrafilter). -/
def Probe (G : Galaxy M E) (x : Row S E) (f : Face) : Prop :=
  ∀ g, ∃ (I : Type) (U : UFrame I), ∃ A z, Rate U f A z ∧ ∃ m, x.Wins U A z m ∧
    ∃ᶠ i in U.f, rdist (G.twirl g (m i)) (m i) ≤ (1/20 : ℝ) * rk (m i)

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
