module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.InclLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-! # Provisioning across Incl -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F : Face} {m n : S.Records}

/-- Incl movement ingredients. -/
structure Railway (t : ℕ → ℕ) (α : house x U F m ⟶ house x U F n) : Prop where
  leg : InclLeg α
  dial {σ : Type} [Fintype σ] {L : Daylot σ} :
    L.Ok F t → Nonempty (InclDial x U F m n L.degree (L.stencil F))

class RailLaw : Prop where
  railway {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {p t F m n} :
    x.Incl U p t F m n 1 → Railway t (x.next U .direct F m F n)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
