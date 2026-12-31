module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Opal

/-!
Uniform common grids for the raw mass. Guts of `WeightLaw`.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

class Cashmere : Prop where
  bolts (k : ℕ) :
    ∃ (m n : ℕ) (_ : NeZero n) (h : S.Fits m n), (k : ℕ∞) ≤ m ∧
      ∀ (l : ℕ) [NeZero l] (g : (l : ℕ∞) ≤ m), S.WeightSpec (opal h g)

lemma cashWeight [S.Cashmere] : S.WeightLaw := by
  constructor
  intro l hl
  obtain ⟨_,_,_,_,g,e⟩ := Cashmere.bolts (S:=S) l
  exact ⟨_,e l g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
