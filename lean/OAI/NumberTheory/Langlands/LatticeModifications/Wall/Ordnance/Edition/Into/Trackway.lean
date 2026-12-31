module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StraightSquare

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance.Edition.Into

open AG Space Lamp Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ] [PlateauAPI R]
    {E : A.Edition σ} {F : A.Edition τ} (b : A.Body) (v : E.Valid)
    {g} (i : E.Into F g) {U V : A.Rig}
    (x : E.chart.shelf.Active U) (y : F.chart.shelf.Active V) (a : U.Arrow V)

theorem ships_leg :
    (Freight.widen E.chart F.chart g).ships
      (x := x) (y := y) (i.leg b v x y a) :=
  ⟨a,rfl⟩

theorem leg_fee :
    (i.leg b v x y a).map.fee = a.transplant.fee := rfl

theorem leg_tunnel :
    (i.leg b v x y a).map.Tunnel a.transplant.map.roof :=
  straight_tunnel i.nonneg (b.ok a.cell) (i.token_price v x.ok y.ok a.cell)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Edition.Into
