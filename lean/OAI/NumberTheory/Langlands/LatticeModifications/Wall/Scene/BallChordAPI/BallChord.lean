module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Ripple

/-! Raw concentric comparison. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

structure BallChordAPI : Prop where
  chord {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {x : C.Strings} {s a b A B t : ℝ} {u : C.Strings → ℝ}
    (hs : 0 < s) (ha : s < a) (hb : a < b)
    (hu : C.FlatWS u (C.ball x s))
    (hA : ∀ y ∈ C.ball x a, A ≤ u y)
    (hB : ∀ y ∈ C.ball x b, B ≤ u y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ C.ball x ((1-t)*a+t*b), (1-t)*A+t*B ≤ u y
  clip {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {b : ℝ} {w} {v : C.Strings → EReal}
    (hb : 0 ≤ b) (hv : C.Wavy b w v) (m : ℝ) (B) :
    C.FlatWS (fun y => Sampling.clip m (v y)) B

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
