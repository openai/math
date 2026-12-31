module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Job
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Separatedness and uniqueness of lifting
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

namespace Crewed
namespace Job

variable {G : Ground} {X Y : Job G}

lemma away_nz {f : X.space ⟶ Y.space}
    (h : X.param.Away Y.param f) :
    Set.MapsTo (ptMap f) X.nz Y.nz := by
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    rw [ptMap_point, nz, nz, Set.mem_compl_iff, Set.mem_compl_iff,
      QC.Sec.zeroSet_field, QC.Sec.zeroSet_field]
    exact fun hx => (h x (isUnit_iff_ne_zero.mpr hx)).ne_zero

structure Thin (X : Job G) : Prop where
  reduced : Reduced X.space
  dense : Dense X.nz

namespace Lift

structure Grip (Z : Y.Lift) : Prop where
  separated : Separated Z.map
  iso : IsoAbove Z.map Y.nz

variable {Z : Y.Lift}

lemma Noble.grip (z : Z.Noble) : Z.Grip :=
  ⟨z.proper.separated,z.iso⟩

lemma Grip.unique (z : Z.Grip) (x : X.Thin)
    {f} (h : X.param.Away Y.param f)
    {a b} (ha : a ≫ Z.map = f) (hb : b ≫ Z.map = f) :
    a = b := by
  subst f
  refine z.separated.ext_dense x.reduced hb.symm (X.space.onSet X.nz).ι ?_ ?_
  · rw [DenseRange, range_ptMap_onSet]
    exact x.dense
  ext _ u : 2
  refine z.iso.unique_app ?_ (congrArg (·.app u.1) hb.symm)
  intro p
  change point ((a ≫ Z.map).app u.1) p ∈ _
  rw [← ptMap_point]
  exact away_nz h (u.2 p)

end Lift
end Job
end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
