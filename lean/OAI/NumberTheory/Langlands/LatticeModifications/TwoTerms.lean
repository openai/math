module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recipe
public import OAI.NumberTheory.Langlands.AG.ChowSupport

/-!
# The two terms, normalized by projections

For the second term, a useful normalization test is projection to the
independent pair of first choices. Even in the equal-step case: a
general pair of choices lies in a unique plane-configuration (n≥2).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space chain Corr

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {x y : Step n E}

namespace Corr.Recipe

def PlaneLocus (F : Set (pair p k [x,x] [x,x]).Pt) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (a : pair p k [x,x] [x,x] (CommAlgCat.of k K)),
    point a ⊥ ∈ F ↔
    let u := (pair.fst ..).app a
    let L := lat.lattice (u.src x.factor)
    let N := lat.lattice (u.tgt x.factor)
    bif x.down then Lat.Down 2 L N else Lat.Down 2 N L

local notation "X₁" => chain p k [x,y]
local notation "Pairs" => pair p k [x,y] [y,x]
local notation "pr" => pair.fst p k [x,y] [y,x]
local notation "via" => pr ≫ src p k [x,y]
local notation "C" => Corr p k [x,y] [y,x]


def Nonreturn (U : Set (X₁).Pt) : Prop :=
  IsOpen U ∧
  (∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (u : X₁ (CommAlgCat.of k K)), point u ⊥ ∈ U ↔ u.src ≠ u.tgt) ∧
  IsIso (pb.snd pr (locus.incl U))

def GraphLocus (U : Set (X₁).Pt) (G : Set (Pairs).Pt) : Prop :=
  ∀ {B P : Space k} {z : P ⟶ Pairs}
    {m : P ⟶ B} {g : B ⟶ latSpace p k n E},
    IsPullback z m (via) g →
    closure (ptMap z ⁻¹' (ptMap pr ⁻¹' U)) = ptMap z ⁻¹' G

variable (p k x y) in
def bothFirst : Pairs ⟶ pb (src p k [x]) (src p k [y]) :=
  pb.lift (rs p k x y) (pair.snd .. ≫ chain.left p k [y] [x]) pair.condition_src

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

def Supported (c : C) (F : Set (Pairs).Pt) : Prop :=
  IsClosed F ∧
  ∃ α : Op (locus.incl F ≫ via), α.HasDegree (- (wordDim [x,y] : ℤ)) ∧
    rel c = α.post (locus.incl F) rfl

def FirstMass (c : C) : Prop :=
  BProper (bothFirst p k x y) ∧
  (rel c).post (bothFirst p k x y)
    (show _ ≫ pb.fst .. ≫ src .. = via from rfl) =
    (ChainOrientation.step x).thenAs
      ((ChainOrientation.step y).base (pb.isPullback (src p k [x]) (src p k [y])).flip) rfl

def SourceMass (c : C) : Prop :=
  (rel c).post pr (show pr ≫ src .. = via from rfl) = orient p k [x,y]

/-- Tie also to the more detailed projective tower recipe. -/
structure Splits (R S c : C) : Prop where
  r : Term R (!y.down) true (h x y) (n - h x y + 1)
  s : Term S y.down false (n - h x y) (h x y + 1)
  rd : R.HasDegree 0
  sd : S.HasDegree 0
  nz : 2 ≤ n → R ≠ 0 ∧ S ≠ 0
  add : c = R + S

end Corr.Recipe

variable (p k n E)
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E] [Crossing p k n E]
open Corr.Recipe

structure TwoTerms : Prop where
  equal (x : Step n E) (hx : x.rank = 1) :
    ∃ S F, Splits (Corr.id ..) S (bare p k x x) ∧
      PlaneLocus F ∧ Supported S F ∧
      (2 ≤ n → FirstMass S) ∧ (n = 1 → S = 0)
  opposite (x y : Step n E) (hx : x.rank = 1) (hy : y.rank = 1)
    (hf : x.factor = y.factor) (hd : x.down ≠ y.down) :
    ∃ R S U G, Splits R S (bare p k x y) ∧
      Nonreturn U ∧ GraphLocus U G ∧
      Supported R G ∧ Supported S (ptMap (pair.fst ..) ⁻¹' Uᶜ) ∧
      (2 ≤ n → SourceMass R) ∧ (n = 1 → R = 0) ∧ FirstMass S

end OAI.NumberTheory.Langlands.LatticeModifications
