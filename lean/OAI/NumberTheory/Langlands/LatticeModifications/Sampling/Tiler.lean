module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Accessible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude
public import OAI.NumberTheory.Langlands.AG.GD.Tile

/-! # Cut system construction interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

/-- Through an exposed point with a marker,
*every* component has compact support. -/
def Hasse.Welcoming {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
    {s : Y.gd.Pixel} {r : ℕ} (H : Hasse s r) : Prop :=
  ∀ i, i ≤ r → ∀ (x : RootPt Y (baseAlg R.k)),
    point x.pt ⊥ ∈ (H.step i).set →
    point x.pt ⊥ ∉ (H.step (i+1)).set →
    ∃ t ≤ H.step i, CompactSupport t ∧
      ∀ y ∈ (H.step i).set, y ⤳ point x.pt ⊥ → y ∈ t.set

class Tiler (R : Roster) : Prop where
  cuts {S : Shape R} {O : Layer S} (Y : Special O) (hy : Charted Y.space)
      (s : Y.gd.Pixel) (d : ℕ)
      (pure : ∀ x : s.space.Pt, IsMin x → HasDim x (S.overhead O.level + d))
      (high : S.Altitude O.level)
      (ht : s.gd.Tiled)
      (L : s.gd.lineR) (hr : RealCoeff.Rational L) (hp : L ∈ s.gd.positive) :
    ∃ H : Hasse s d, H.Proper (S.overhead O.level) ∧ H.Welcoming ∧ H.line = L

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
