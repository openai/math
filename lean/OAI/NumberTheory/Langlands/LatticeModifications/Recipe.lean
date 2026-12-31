module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.MatricesDab
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.GrassBasic

/-!
# Exchange recipe target

Two terms: R (first choose the new y), E (first choose the old y).
Each is a tower of ordinary projective choices over the initial x
and has the corresponding normalization.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {u v : List (Step n E)}
  [ChowBM k] [Biv (Space k)] [Orientation k]

namespace Corr.Recipe

variable (p)

/-- One projective bundle stage with its tautological line. -/
def OrdinaryPB {X Y : Space k} (r : ℕ) (π : X ⟶ Y) (α : Op π) (L : QC X) : Prop :=
  Zariski X ∧ IsPerfect p X ∧ PerfectLocal p X ∧ BProper π ∧
  ∃ (M : QC Y) (_ : M.HasRank r) (q : X ⟶ Grass M 1)
    (e : q ≫ Grass.π .. = π),
    PerfectEquiv p q ∧ BProper q ∧ α.post q e = flatOp _ ∧
    Nonempty (L ≅ (QC.pull q).obj (Grass.Q ..))

variable (k) (x y : Step n E)

/-- New or old y page, in the sign convention positive along lines. -/
def line (t : Bool) : QC (pair p k [x,y] [y,x]) :=
  if y.down then pair.page p k x y t else QC.dual (pair.pageBund p k x y t)

/-- Forget to the first x. -/
def rs : pair p k [x,y] [y,x] ⟶ chain p k [x] :=
  pair.fst .. ≫ chain.left p k [x] [y]

variable {p k x y}

/-- The given wing identifies with the zero locus of the indicated blot. -/
def Cuts {X : Space k} (j : X ⟶ pair p k [x,y] [y,x]) (d : Bool) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p],
    Set.BijOn (j.app (A := A)) Set.univ {a | (pair.blot p k x y d).eval a = 0}

variable [ChainOrientation p k n E]

/-- Push from a projective tower. -/
def Term (c : Corr p k [x,y] [y,x]) (d t : Bool) (r s : ℕ) : Prop :=
  ∃ (Y X : Space k) (π : Y ⟶ chain p k [x]) (σ : X ⟶ Y)
    (α : Op π) (β : Op σ) (L : QC Y)
    (j : X ⟶ pair p k [x,y] [y,x])
    (_ : j ≫ rs p k x y = σ ≫ π)
    (e : j ≫ pair.fst .. ≫ chain.src .. = σ ≫ π ≫ chain.src ..),
    OrdinaryPB p r π α L ∧ OrdinaryPB p s σ β ((QC.pull j).obj (line p k x y (!t))) ∧
    Nonempty ((QC.pull j).obj (line p k x y t) ≅ (QC.pull σ).obj L) ∧
    Cuts j d ∧ BProper j ∧
    rel c = (((ChainOrientation.step x).thenAs α rfl).thenAs β rfl).post j e

variable (x y)

def h : ℕ := if x.down = y.down then 1 else n - 1

variable {x y}

/-- Same-factor recipe. -/
def Sum (c : Corr p k [x,y] [y,x]) : Prop :=
  ∃ R S, Term R (!y.down) true (h x y) (n - h x y + 1) ∧
    Term S y.down false (n - h x y) (h x y + 1) ∧
    R.HasDegree 0 ∧ S.HasDegree 0 ∧ (2 ≤ n → R ≠ 0 ∧ S ≠ 0) ∧
    c = R + S

end Corr.Recipe

variable (p k n E) [ChainOrientation p k n E] [Crossing p k n E]

structure ExchangeRecipe : Prop where
  same {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor) :
    Corr.Recipe.Sum (Corr.bare p k x y)
  distinct {x y : Step n E} (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor ≠ y.factor) :
    ∃ (f : chain p k [x,y] ⟶ chain p k [y,x])
      (e : f ≫ chain.ends .. = chain.ends ..),
      Corr.bare p k x y = Corr.graph f e

end OAI.NumberTheory.Langlands.LatticeModifications
