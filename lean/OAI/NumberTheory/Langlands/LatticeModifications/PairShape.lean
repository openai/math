module

public import OAI.NumberTheory.Langlands.LatticeModifications.ToastPair
import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.LatticeModifications.ChainProper
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# On the inlet

Parallel to `PairProper` (including some identical proof);
to avoid rebuild churn upstream of large closures.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space chain

theorem pair.fst_shape (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] [Grass.API]
    (u v : List (Step n E)) :
    Representable (pair.fst p k u v) ∧ Separated (pair.fst p k u v) ∧
      UniversallyClosed (pair.fst p k u v) := by
  let f := pb.fst (src p k u) (src p k v) ≫ tgt ..
  let g := pb.snd (src p k u) (src p k v) ≫ tgt ..
  have h : ClosedImm (latSpace.tube f g 0).ι :=
    latSpace.tube_closed _ fun x =>
      (near x.val.1).symm.commens.trans (by
        change Commens ((src ..).app _) _
        rw [x.property]
        exact (near x.val.2).commens)
  let i : pair p k u v ⟶ (latSpace.tube f g 0).space :=
    (latSpace.tube ..).lift (pb.lift _ _ pair.condition_src)
      (fun x => Within.zero.mpr (congrArg Prod.snd x.property))
  let j : (latSpace.tube f g 0).space ⟶ pair p k u v :=
    pair.lift ((latSpace.tube f g 0).ι ≫ pb.fst ..) ((latSpace.tube f g 0).ι ≫ pb.snd ..)
      (Space.hom_ext fun _ x => x.val.property)
      (Space.hom_ext fun _ x => Within.zero.mp x.property)
  have : IsIso i := ⟨j,rfl,rfl⟩
  have l := ClosedImm.comp (.of_isIso i) h
  have d := (pb.isPullback (src p k u) (src p k v)).flip
  exact ⟨l.affine.representable.comp ((src_representable ..).base d),
    l.affine.separated.comp ((src_separated ..).base d),
    l.universallyClosed.comp ((src_universallyClosed ..).base d)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
