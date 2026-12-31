module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-! # Dimension pack for decks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}

def Layer.count (O : Layer S) (d : ℕ) := Fintype.card (S.Wing O.level) + d

lemma Layer.count_eq (O : Layer S) [NeZero O.level] (d : ℕ) :
    (O.count d : ℤ) = S.overhead O.level + d := by
  rw [count,S.overhead_eq,Nat.cast_add]

namespace Deck

structure Firm (Y : Deck O σ) (d : ℕ) : Prop extends Y.Valid where
  hd : d = Nat.card S.Rung + Nat.card σ
  sp : Charted Y.special.space
  closed : ClosedImm Y.spIncl
  range : Set.range (ptMap Y.spIncl) = Y.timeSec.zeroSet
  generic : Y.generic = Y.timeSec.zeroSetᶜ
  pure : PureDim Y.space (O.count d + 1)
  pure_sp : PureDim Y.special.space (O.count d)
  raw {U : Space R.k} (u : U ⟶ Y.space) :
    Etale u → Set.range (ptMap u) ⊆ Y.generic → Etale (u ≫ Y.vRaw)

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
