module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Atrium
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TestDesk
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Vane
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.VG
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody

/-! # Stress API -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Wall

class Soundness (R : Roster) : Prop where
  sound {S : Shape R} {O : Layer S} [NeZero O.level]
      {σ : Type} {Y : Deck O σ} {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround} {C : Scene S F}
      {s : Y.special.gd.Pixel} {Z Z' : Set (Y.space F.ring)} {P : Y.Spar}
      {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
      {ct : Y.Activation r C} {crest : Y.Crest ct}
      {X : Type} [MulAction R.JAll X] {W : World C σ X}
      {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
      (v : Atrium H) (rings : Rings r H.line) (axles : Axled B) (pulsed : Pulsed B)
      (w : Workshop W ct P Z B N ℓ m u)
      (correct : crest.Correct P)
      (tape : W.Tape crest s Z' (price H.line) ℓ m u) :
    (glass B ct W ℓ).Sound (VG F.K) N H.q (fun g => u g.site) m

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
