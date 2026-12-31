module

public import OAI.NumberTheory.Langlands.Hyper.Res

/-!
# Column points and disjointness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

/-- System of neighbourhoods for column points (P3 §22). Arrow direction:
`i ≤ j` means `j` is a refinement. -/
structure Columns (J : GrothendieckTopology C) where
  I : Type 1
  [order : Preorder I]
  X : I → C
  col : I → Set ℕ
  edge {i j} : i ≤ j → (X j ⟶ X i)
  edge_id (i) : edge (le_refl i) = 𝟙 _
  edge_trans {i j l} (h : i ≤ j) (k : j ≤ l) : edge (h.trans k) = edge k ≫ edge h
  /-- Each nonempty column set gives a directed point and points are compatible.
  We only need neighbourhoods with full column set and refinements controlled by
  upper bounds; no monotonicity of actual columns along all edges required. -/
  exists_col (s : Set ℕ) (h : s.Nonempty) : ∃ i, col i = s
  common (s : Set ℕ) (h : s.Nonempty) (i j) :
    col i ⊆ s → col j ⊆ s → ∃ l, i ≤ l ∧ j ≤ l ∧ col l = s
  cover (i) (R : Sieve (X i)) (h : R ∈ J (X i)) :
    ∃ j, ∃ h : i ≤ j, col j = col i ∧ R (edge h)

attribute [instance] Columns.order

/-- Witness for the disjointness property. Pulled back from comparison at the total stalk. -/
structure Perp (D : Columns J) (P : Sys k C) where
  rel (i) : P.obj (D.X i) → P.obj (D.X i) → Prop
  zero (i y) : rel i 0 y
  symm {i x y} : rel i x y → rel i y x
  add {i x x' y} : rel i x y → rel i x' y → rel i (x+x') y
  smul {i x y} (r : k) : rel i x y → rel i (r • x) y
  refine {i j} (h : i ≤ j) (x y) :
    rel j (P.res (D.edge h) x) (P.res (D.edge h) y) ↔ rel i x y
  disjoint {i j l} (hi : i ≤ l) (hj : j ≤ l) :
    Disjoint (D.col i) (D.col j) →
    ∀ x y, rel l (P.res (D.edge hi) x) (P.res (D.edge hj) y)

end OAI.NumberTheory.Langlands.Hyper
