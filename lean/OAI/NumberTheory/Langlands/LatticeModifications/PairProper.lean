module

public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.LatticeModifications.Tube

/-! Incidence properness. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
  [BM (Space k)] [Biv (Space k)] [ChowModelAPI k]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

theorem pairProper : PairProper p k n E where
  proper u v := by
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
    exact ((BProper.iso i).comp h.bproper).comp ((src_proper ..).base (pb.isPullback ..).flip)

end OAI.NumberTheory.Langlands.LatticeModifications
