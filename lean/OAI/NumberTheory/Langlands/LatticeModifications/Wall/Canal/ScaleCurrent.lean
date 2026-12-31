module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Meridian
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Freight

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Canal
open AG Ordnance Lamp

variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
    {σ τ : Type} [Finite σ] [Finite τ]

/-- Freight sailed on the meridian. -/
def freight (b : (mate A B).ChartBook σ) (a : A.ChartBook τ)
    (g : Chord (mate A B) σ A τ) (o : Current S S') :
    Freight b a g := ⟨Meridian o⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
