module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Slack

/-!
# # Surjectivity for a curtain
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S S' : Shape R} {A : Space R.k}

lemma mini {r : Reed S} (v : r.Valid) : MiniEtale r.base :=
  fun _ _ h => ⟨h.domain,v.etale h⟩

lemma diagonal {r : Reed S} (v : r.Valid) :
    OpenImm (Space.diagonal r.base) := (mini v).diagonal v.chart

namespace Curtain

variable {G : GD A} {n : ℕ} {r : Reed S} {D : Setting R} {p : Scan D r}
  {ι : Type} {C : Channel G r S' n} {dot : Bows S S'}
  {P : ι → Probe S' D} {Z : Screen D S'} (c : Curtain C dot p P Z)

lemma eyelet_open [Finite ι] : OpenImm c.eyelet.ι := by
  apply Window.openImm
  exact Window.all (fun i => Window.eq (diagonal (P i).valid)
    (pb.fst _ _ ≫ (c.hoist i).f) (pb.snd _ _ ≫ (c.test i).f)
    (hom_ext fun _ w => c.base_pair w i))
lemma hang_onto (f : Flush C dot p) : Function.Surjective (ptMap c.hang) := by
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    let L := AlgebraicClosure K
    let g : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k L :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom _ _ _)
    have : CharP L R.p := charP_of_injective_algebraMap (algebraMap R.k _).injective _
    have := (VClosed.field L).perfect R.p
    obtain ⟨i,j,d,m,e,e'⟩ := f (A.map g x)
    obtain ⟨w,h,_⟩ := c.pair _ _ _ _ m e e'
    refine ⟨point w ⊥,?_⟩
    rw [ptMap_point,h,point_map,Subsingleton.elim (primeMap g ⊥) ⊥]

lemma hang_fpqc [Finite ι] [ChartedAPI R.k] (v : Z.toLayer.reed.Valid)
    (f : Flush C dot p) :
    FpqcSurj c.hang :=
  slack v.chart (mini v) c.eyelet_open.etale (c.hang_onto f)

end Curtain
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
