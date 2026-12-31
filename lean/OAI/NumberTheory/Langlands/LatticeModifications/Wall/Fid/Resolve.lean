module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RecipeFacts
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.ECy.Clip

/-!
Side statement: you can always apply the recipe splitting stage
into components and using real expansions into proper Cartier cuts.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [ChartChow R.k] {S : Shape R} {X : Space R.k}

/-- Substage. -/
structure Slice (H : GD X) (n : ℤ) (U : Set X.Pt) where
  Y : Space R.k
  I : GD Y
  j : Y ⟶ X
  closed : ClosedImm j
  F : GD.Map I H j
  cart : Cup.Cart F
  charted : Charted Y
  dim : DimLE Y n
  image : Set.range (ptMap j) = U

/-- Splitting and line expansion facts at one stage. -/
structure Resolved (H : GD X) (n : ℤ) : Prop where
  finite : Set.Finite {x : X.Pt | HasDim x n}
  stable (x : X.Pt) (hx : HasDim x n) : H.Stable (closure {x})
  cycle (x : X.Pt) (hx : HasDim x n) :
    ∃ s : Slice H n (closure {x}), IrreducibleSpace s.Y.Pt ∧
      (∃ y : s.Y.Pt, Dense ({y} : Set s.Y.Pt) ∧ HasDim y n) ∧
      ∀ z : ECy X n, ∃ w, ECy.push s.j w = ECy.clip {x} z
  line (x : X.Pt) (hx : Dense ({x} : Set X.Pt)) (L : H.lineR) (hL : L ∈ Cup.port H) :
    L ∈ Submodule.span ℝ {D | D ∈ Cup.port H ∧ ∃ d : Cup.Stroke H, x ∉ d.zeros ∧ d.cl = D}
  slice (x : X.Pt) (hx : Dense ({x} : Set X.Pt)) (d : Cup.Stroke H) (h : x ∉ d.zeros) :
    Nonempty (Slice H (n-1) d.zeros)

structure Resolve (S : Shape R) : Prop where
  stage {O : Layer S} (ho : O.Valid) (high : 0 < O.level)
    {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {n} :
    Present n H f → Resolved H n

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
