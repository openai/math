module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Ripple

/-! Native concentric comparison. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

structure BoxChordAPI : Prop where
  full {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {x : C.Strings} {a b : S.Depths} {A B t : ℝ} {u : C.Strings → ℝ}
    (ha : a.Native) (hb : b.Native)
    (hab : a ≤ b)
    (hu : C.FlatWS u (C.box x a))
    (hA : ∀ y ∈ C.box x a, A ≤ u y)
    (hB : ∀ y ∈ C.box x b, B ≤ u y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ C.box x ((1-t) • a + t • b), (1-t)*A+t*B ≤ u y

lemma BoxChordAPI.chord (api : BoxChordAPI) {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} {x : C.Strings} {s a b : S.Depths} {A B t : ℝ} {u : C.Strings → ℝ}
    (_hs : s.Native) (ha : a.Native) (hb : b.Native)
    (hsa : ∀ i j, s i j < a i j) (hab : a ≤ b)
    (hu : C.FlatWS u (C.box x s))
    (hA : ∀ y ∈ C.box x a, A ≤ u y)
    (hB : ∀ y ∈ C.box x b, B ≤ u y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ C.box x ((1-t) • a + t • b), (1-t)*A+t*B ≤ u y :=
  api.full ha hb hab (fun hv f hf => hu hv f fun z =>
    C.antitone_box x (fun i j => (hsa i j).le) (hf z)) hA hB ht

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
