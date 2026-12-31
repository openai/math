module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Dress
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Dot

/-!
# Clearance and budget for dressed invoice ties

The clearance is just a condition on one side of a paired request.
It does not depend on the actual invoice, nor even on the rig or
Ordnance. Similarly the resulting budget.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Peak Lab

variable {R : Roster} {S : Shape R} {σ : Type}

structure Wall.Brocade.Clearance (m : Brocade S) (d : Dial S σ)
    (u : S.Panel → σ → ℝ) (hx : σ → ℚ) (r : ℝ) : Prop where
  pos : 0 < r
  backs : S.Backs m.aperture (d.width (qr hx)) r
  bounds (j i) : |r * u j i| ≤ hx i

def Regalia.budget (a : Regalia σ) (j : ℕ) (r : ℝ) : Budget :=
  ⟨⟨j,2 * Subunion.dot a.poly,1⟩,r⟩

end OAI.NumberTheory.Langlands.LatticeModifications
