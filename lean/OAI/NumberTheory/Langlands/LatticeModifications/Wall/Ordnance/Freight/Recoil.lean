module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


/-- Shipping along q can be preceded by shipping along p
and gives exactly chamber refinement fees and widths.
-/
def Freight.Recoil {g : Chord B τ A σ} (q : Freight d b g) (p : Freight b d f) :=
  ∀ {X Y Z} {x : b.shelf.Active X} {y : d.shelf.Active Y} {z : b.shelf.Active Z}
    (i : Freighter f x y) (j : Freighter g y z), p.ships i → q.ships j →
    ∀ k : Freighter (.refl ..) x z, (localRoute b).ships k →
      j.map.comp i.map = k.map

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
