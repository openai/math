module

public import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Lobe.Creation
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Insertion
public import OAI.NumberTheory.Langlands.AG.Integrate
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Weft of a tile

A mosaic supplies a lobe of chains made from flags along that mosaic.
We define its creation correspondence, and weft (the corresponding
chain cut). Contracting with the weft is transpose to creation.

We also state two laws: `InsertionLaws` (localization formula),
`WeftSelfPair` (self-pairing formula).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)}

variable [BM (Space k)] [Biv (Space k)]

variable (p k)
variable (a : Mosaic w)

namespace Mosaic

omit [BM (Space k)] [Biv (Space k)] in
/-- Paths along this mosaic as an instance of lobe geometry. -/
def lobe : Lobe p k w where
  space := a.tile p k
  base := a.tileBase p k
  path := a.tileChain p k
  path_src := a.tileChain_src ..
  path_tgt := a.tileChain_tgt ..

variable [TileOrientation p k n E] [ChainOrientation p k n E]

/-- Mosaic creation. -/
def create : Corr p k [] w :=
  (a.lobe p k).create (a.tileOrient p k)

/-- Weft, giving a class with support in the tile. -/
def weft : Op (a.tileChain p k) :=
  (a.lobe p k).shrink (a.tileOrient p k)

variable [TileOrientationLaws p k n E] [ChainOrientationLaws p k n E]

lemma weft_degree : (a.weft p k).HasDegree a.dim := by
  have d : (a.dim : ℤ) = -a.dim - -(wordDim w : ℤ) := by
    rw [a.wordDim_eq]
    omega
  rw [d]
  exact (chain.orient_strong ..).divide_degree (a.tileChain_proper ..).rep
    (a.tileChain_src ..) (a.tileOrient_strong ..).degree

lemma orient_weft :
    (chain.orient ..).thenAs (a.weft p k) (a.tileChain_src ..) = a.tileOrient p k :=
  (chain.orient_strong ..).then_divide (a.tileChain_proper ..).rep _ _

variable [PairProper p k n E]

lemma create_degree : (a.create p k).HasDegree (-a.dim : ℤ) :=
  (a.lobe p k).create_degree (a.tileOrient_strong ..).degree

variable [ProperCancel (Space k)]

omit [ChainOrientationLaws p k n E] [ChainOrientation p k n E] in
lemma lobe_proper : (a.lobe p k).Proper :=
  BProper.of_comp (g := pair.fst ..) (a.tileChain_proper p k) (pair.fst_proper ..).rep

lemma transpose_create :
    Corr.transpose (a.create p k) = (a.lobe p k).contract (a.weft p k) :=
  (a.lobe p k).transpose_create (a.lobe_proper p k) _

end Mosaic

omit [BM (Space k)] [Biv (Space k)] in
lemma Mosaic.tileChain_self :
    IsPullback (𝟙 _) (𝟙 _) (a.tileChain p k) (a.tileChain p k) :=
  .of_horiz_isIso_mono ⟨rfl⟩

variable [TileOrientation p k n E] [ChainOrientation p k n E]

variable (n E) in
/-- The creation correspondence localizes to split flags. -/
class InsertionLaws [CorrMatrix p k n E] : Prop where
  insertion {w : List (Step n E)} (a : Mosaic w) : a.IsInsertion (a.create p k)

lemma Mosaic.create_insertion [CorrMatrix p k n E] [InsertionLaws p k n E] :
    a.IsInsertion (a.create p k) :=
  InsertionLaws.insertion a

variable (n E) in
/-- Integrated self-intersection. -/
class WeftSelfPair : Prop where
  self_pair {w : List (Step n E)} (a : Mosaic w) :
    (a.tileOrient p k).integral ((a.weft p k).base (a.tileChain_self ..)) =
      a.selfScalar • 1

lemma Mosaic.weft_self_pair [WeftSelfPair p k n E] :
    (a.tileOrient p k).integral ((a.weft p k).base (a.tileChain_self ..)) =
      a.selfScalar • 1 :=
  WeftSelfPair.self_pair a

end OAI.NumberTheory.Langlands.LatticeModifications
