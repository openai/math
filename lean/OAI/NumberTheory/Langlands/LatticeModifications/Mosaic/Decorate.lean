module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weft

/-! # Creation decorated with a class of the tile -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} [BM (Space k)] [Biv (Space k)]
  [TileOrientation p k n E] [ChainOrientation p k n E]
  (a : Mosaic w)

def decorate : A (a.tile p k) →ₗ[ℚ] Corr p k [] w :=
  (a.lobe p k).create.comp (Op.thenAsₗ (Category.id_comp _) (a.tileOrient p k))

variable [TileOrientationLaws p k n E]

lemma decorate_one : a.decorate p k 1 = a.create p k := by
  erw [decorate,LinearMap.comp_apply,Op.thenAsₗ_apply,A.one_def,
    Op.thenAs_unit _ (a.tileBase_proper ..).rep]
  rfl

variable [ChainOrientationLaws p k n E] [PairProper p k n E]

lemma decorate_degree {i : ℤ} {u : A (a.tile p k)} (h : u.HasDegree i) :
    (a.decorate p k u).HasDegree (-a.dim + i) :=
  (a.lobe p k).create_degree ((a.tileOrient_strong ..).degree.thenAs h _)

variable [ProperCancel (Space k)]

lemma transpose_decorate (u : A (a.tile p k)) :
    Corr.transpose (a.decorate p k u) =
      (a.lobe p k).contract ((a.weft p k).thenAs u (Category.id_comp _)) := by
  erw [decorate,LinearMap.comp_apply,
    Lobe.transpose_create _ (a.lobe_proper ..), Lobe.shrink, ← orient_weft,
    Op.thenAsₗ_apply _ u,
    Op.assoc _ _ _ (chain.src_proper ..).rep (a.tileChain_proper ..).rep
      (.id _) _ _ (Category.id_comp _) (a.tileChain_src ..),
    (chain.orient_strong ..).divide_then (a.tileChain_proper ..).rep]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

