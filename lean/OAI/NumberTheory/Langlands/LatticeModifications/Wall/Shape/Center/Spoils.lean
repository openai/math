module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Treasure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Gilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Codex.Cord

/-! # Bare currency: spoils interface

Ordinary and weighted-peak mask formulas, end result: Treasure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]

class Spoils (S : Shape R) : Prop where
  win : S.RankOne → ∃ h : ℕ, ∀ {c : S.Center} (k : c.Chronicle) (P : c.Codex) (B : S.Batan),
    k.Blue → k.form = P.form B →
    (∀ (T : Trait S) n, T.Clips n → ∃ s : k.Listed T n, h ≤ (k.latch T n s).level ∧
      Nonempty ((k.latch T n s).Gilt P)) →
    k.Treasure

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
