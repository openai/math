module

public import OAI.NumberTheory.Langlands.LatticeModifications.ThreadLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Cancel
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Canonical tile orientation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E] [Grass.API]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]

namespace TileOrientation

@[instance_reducible] def canonical : TileOrientation p k n E where
  orient a := (flatOp (a.loom (latSpace.red p k n))).thenAs
    (a.thread_perfect p k).bequiv.op (a.thread_base p k)

variable [GrassChowAPI k]

lemma threadLaws [FlatBasic k] :
    letI := canonical p k n E
    ThreadLaws p k n E :=
  letI := canonical p k n E
  { proper := fun a => (a.thread_perfect p k).bequiv
    orient_loom := fun a =>
      Op.thenEquiv_post (a.loom_rug p k).flat.rep
        (a.thread_perfect p k).bequiv _ (a.thread_base p k) }

variable [TileOrientation p k n E] [ThreadLaws p k n E]

lemma eq_canonical {w : List (Step n E)} (a : Mosaic w) :
    a.tileOrient p k = (canonical p k n E).orient a :=
  (Op.post_bijective (a.loom_rug p k).proper.rep (a.thread_bequiv p k)
    (a.thread_base p k)).1 ((a.thread_post p k).trans
      (Op.thenEquiv_post (a.loom_rug p k).proper.rep (a.thread_bequiv p k) _ _).symm)

lemma strong [FlatAPI k] {w : List (Step n E)} (a : Mosaic w) :
    (a.tileOrient p k).Strong (-a.dim : ℤ) := by
  rw [eq_canonical p k]
  exact add_zero (-a.dim : ℤ) ▸ (a.loom_rug p k).strong.thenAs
    (a.thread_perfect p k).homotopy.toStrong (a.thread_base p k)

omit [ChowModelAPI k] in
lemma base_proper {w : List (Step n E)} (a : Mosaic w) : BProper (a.tileBase p k) :=
  a.thread_base p k ▸ (a.thread_bequiv p k).proper.comp (a.loom_rug p k).proper

lemma laws [FlatAPI k] [ProperCancel (Space k)]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E] :
    TileOrientationLaws p k n E where
  strong := strong p k n E
  proper a := .of_comp (base_proper p k _ _ a) (chain.src_proper p k _).rep
  properBase := base_proper p k n E

end TileOrientation

end OAI.NumberTheory.Langlands.LatticeModifications
