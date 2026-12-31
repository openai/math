module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag

/-!
# Bare flexible trade credential
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
variable {R : Roster} {S : Shape R} {c : S.Center} (k : c.Chronicle)

structure Blue : Prop where
  pos : 0 < k.market.aperture
  trade (A : Ordnance S) (n : ℕ+) : A.T.Clips n → A.N = .exactOnly S →
    A.D.Portrait → A.Epoch → k.market.Trade A () n

variable {k}

lemma Blue.usable (t : k.Blue) (A : Ordnance S) (n : ℕ+)
    (u : A.Usable) : A.Epoch → k.market.Trade A () n :=
  t.trade A n (.inl u.solid) u.exactOnly u.portrait

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
