module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Weight operator input for local purity -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open Cell

local notation "s" => Sp.pt (RingHom.id ℂ)

/-- The grading operator from a functorial weight splitting of Betti cohomology. -/
structure WeightData where
  op (X : Cell (SchFT ℂ)) (i : ℤ) : Module.End ℂ (X.HB s ℂ i)
  pull {X Y : Cell (SchFT ℂ)} (f : X ⟶ Y) (i : ℤ) (x) :
    op X i (pullB s ℂ i f x) = pullB s ℂ i f (op Y i x)
  boundary {X Y : Cell (SchFT ℂ)} (f : X ⟶ Y) {i j : ℤ} (h : i+1=j) (x) :
    op (cone f) j (δB s ℂ f h x) = δB s ℂ f h (op X i x)
  pure (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] (i : ℤ) (x) :
    op (single X) i x = i • x

def Weights : Prop := Nonempty WeightData

end OAI.NumberTheory.Transcendence.Deep.Weil
