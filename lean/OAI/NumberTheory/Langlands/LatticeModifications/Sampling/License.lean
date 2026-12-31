module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Compatible
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Polar

/-! # General sampler service -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

/-- Abstract credential for activation and fees with a specified
crest and spar. -/
structure License (R : Roster) where
  Certifies {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
      {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround} {C : Scene S F}
      {ct : Y.Activation r C} :
    Y.Crest ct → Y.Spar → Tariff Y D C → Prop

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

/-- Selected root's vector residue is zero. -/
def StillCenter (s : Y.special.gd.Pixel) : Prop :=
  ∀ x : RootPt Y.special R.home, point x.pt ⊥ ∈ s.set →
    ∀ i, Y.vec.app (Y.spIncl.app x.pt) i = (0 : R.Coord R.home)

variable (R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

class Licensed (law : License R) : Prop where
  fair {S : Shape R} {O : Layer S} [NeZero O.level]
      {σ : Type} [Finite σ] {Y : Deck O σ}
      {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround} {C : Scene S F}
      {ct : Y.Activation r C}
      (crest : Y.Crest ct) (P : Y.Spar) (vertical : Tariff Y D C)
      (s : Y.special.gd.Pixel) (Z : Set (Y.space F.ring)) (L : EPicR s.gd)
      (cert : law.Certifies crest P vertical)
      (high : S.Altitude O.level)
      (valid : Y.Valid) (sel : Y.Selects s) (close : Y.Clings Z s)
      (still : StillCenter s) (tiled : s.gd.Tiled) (pos : L ∈ s.gd.positive)
      {X : Type} [MulAction R.JAll X] (W : World C σ X)
      (hw : W.Valid) (hc : W.Compatible ct P) (hp : W.WithPolars)
      (d : ℕ) (hd : d = Nat.card S.Rung + Nat.card σ) :
    (W.counter crest s vertical Z L).Fair (VG F.K) (taxes Y r d s L) d

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
