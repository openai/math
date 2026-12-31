module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Appointment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Carry.CarryBag

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT

open AG Space Filter Ordnance Lamp Mint

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {σ τ : Type} [Finite σ] [Finite τ]

def Spills (A B : Ordnance S) (d : Dial S σ) (g : Dial S τ)
    (f : Chord (A.usingLabels B.D) σ B τ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) :=
  ∀ {a : ℕ} {x : Input S i a} (u : Plan (A.usingLabels B.D) d i j e x),
    ∃ (v : Plan B g i j e x),
      (∀ ⦃P K t⦄, u.offer.Menu P K t → v.offer.Menu P K t) ∧
      Nonempty (Offer.Carry A u.offer v.offer f 0 (fun x => u.offer.CanTest x.V x.plaque))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
