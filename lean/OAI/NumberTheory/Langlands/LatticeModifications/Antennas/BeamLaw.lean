module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LensDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LensLeg

/-! # Provisioning across Air -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission Supply PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}

/-- Lens movement ingredients. -/
structure Beam (t : ℕ → ℕ) {π : U.Branch V}
    (P : Projector (x.lot U F m) (y.lot V F n) π) (α : house x U F m ⟶ house y V F n) :
    Prop where
  leg : LensLeg P α
  dial {σ : Type} [Fintype σ] {L : Daylot σ} :
    L.Ok F t → Nonempty (LensDial P L.degree (L.stencil F))

class BeamLaw : Prop where
  beam {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I J : Type} {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
    {U : UFrame I} {V : UFrame J} {π : U.Branch V}
    {k : Shift x π y} {p q t F m n} :
    k.Air p q t F m n 1 →
    Beam t (k.projector F m n) ((bareDepot K .direct).emit k F m n)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
