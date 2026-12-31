module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Ripple

/-!
# Centered interpolation at fixed contact

Test a flat potential at pairs linked at one prescribed depth-profile.
As the root (on either chosen side) approaches a return center, the box
minimum admits **radial lower bounds**, interpolating between two return
depths with *no* change of contact condition. This is used for the second
radial interpolation in positive-column comparison.

Return box depths here are strictly positive.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

def bend (C : Scene S F) (d : S.Depths) (side : Bool) (z : C.Strings) (h : ℝ) :
    Set C.duo.Strings :=
  {x | mate x side ∈ C.ball z h ∧ C.Near d (mate x false) (mate x true)}

structure BendAPI : Prop where
  accord {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
      {C : Scene S F} {d : S.Depths} (hd : d.Native)
      {side : Bool} {z : C.Strings} {u : C.duo.Strings → ℝ} {x y a b θ : ℝ}
      (hx : 0 < x) (hy : 0 < y) (ht : θ ∈ Set.Icc (0 : ℝ) 1)
      (hu : C.duo.FlatWS u (C.bend d side z (min x y)))
      (ha : ∀ p ∈ C.bend d side z x, a ≤ u p)
      (hb : ∀ p ∈ C.bend d side z y, b ≤ u p) :
      ∀ p ∈ C.bend d side z ((1 - θ) * x + θ * y), (1 - θ) * a + θ * b ≤ u p

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
