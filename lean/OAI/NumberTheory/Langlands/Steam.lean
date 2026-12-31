module
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stand

/-! Mini-étale pull rules used in the screen rate construction. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory Set

variable {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}

lemma Charted.open_of_closedImm (hy : Charted Y) {j : X ⟶ Y} (hj : ClosedImm j)
    (ho : IsOpen (range (ptMap j))) : OpenImm j := by
  let i := (Y.onSet (range (ptMap j))).ι
  have hi : OpenImm i := openImm_onSet ho
  have e : range (ptMap i) = _ := range_ptMap_onSet _
  obtain ⟨u,hu⟩ := hi.exists_lift j e.ge
  obtain ⟨v,hv⟩ := hj.exists_lift (hy.openImm hi).reduced i e.le
  have := ChartDimAPI.mono (ChartDimAPI.closed_immersion hj)
  have : IsIso u := by
    refine ⟨v,(cancel_mono j).mp ?_,(cancel_mono i).mp ?_⟩ <;>
      simp only [Category.assoc,hv,hu,Category.id_comp]
  rw [← hu]
  exact (OpenImm.of_isIso _).comp hi

end OAI.NumberTheory.Langlands.AG
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading

open AG Space _root_.CategoryTheory
variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
lemma spBase_lands (r : Reading D O) (b : Badge S (baseAlg R.k)) (d) :
    O.spBase.app (r.lands b d) = b.low O.level := by
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  exact r.base _ _

class Steam (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChartChow k] : Prop where
  base {X Y T U : Space k} {u : Y ⟶ X} (hx : Charted X) (hy : Charted Y)
    (hu : MiniEtale u) (ht : Charted T) {a : T ⟶ X} {a' : U ⟶ Y} {v : U ⟶ T}
    (s : IsPullback a' v u a) : MiniEtale v
  dim {X Y : Space k} {u : Y ⟶ X} (hx : Charted X) (hy : Charted Y)
    (hu : MiniEtale u) {n} : DimLE X n → DimLE Y n
  valid {X Y : Space k} {u : Y ⟶ X} (hx : Charted X) (hy : Charted Y)
    (hu : MiniEtale u) : (Cup.Tether.etale u).Valid 0
  pull_comp {X Y Z : Space k} {u : Z ⟶ Y} {v : Y ⟶ X} (hu : MiniEtale u) (hv : MiniEtale v)
    {n} (z : ECy X n) :
    ECy.pull u (ECy.pull v z) = ECy.pull (u ≫ v) z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reading
