module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Auxiliary panel chart -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space
variable (R : Roster)

namespace Shape

variable {R} (S : Shape R) (j : S.Aux)

abbrev auxStep : Step ((S.profile j.1).dim j.2 + 1) Unit :=
  (S.profile j.1).step (.inr j.2)

abbrev auxPlane := AffSpace (pt R.k) (S.auxStep j).UpperIdx

structure AuxSlice {Y : Space R.k} (z : Y ⟶ S.auxPlane j) (i : Y ⟶ S.auxSlot j) where
  pe : PerfectEquiv R.p z
  g : MatUnit ((S.profile j.1).dim j.2 + 1) R.k
  target {A : CommAlgCat.{0} R.k} [PerfectRing A R.p] (y : Y A) :
    (perfection.proj ..).app (i.app y) =
      Far.dimmer (MatUnit.map (algebraMap R.k A) g * (S.auxStep j).upper (z.app y).2 ())

end Shape

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

class AuxSliceLaw : Prop where
  chart (S : Shape R) {j : S.Aux} {Y : Space R.k} [Zariski Y] [PerfectLocal R.p Y]
      {z : Y ⟶ S.auxPlane j} {i : Y ⟶ S.auxSlot j}
      (h : S.AuxSlice j z i) :
    OpenImm i ∧
    ((S.auxOrientSlot j).thenAs (flatOp i) rfl).post z rfl =
      flatOp (toPt _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
