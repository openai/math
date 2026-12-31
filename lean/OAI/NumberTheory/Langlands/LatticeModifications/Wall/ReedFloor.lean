module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.GD.FloorTemple
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# All valid reeds in the bright range have floor geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

namespace Reframe.Equivariant

variable {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs} {l : ℕ∞}
  {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y}

lemma reed_cart (e : P.Equivariant Q f) : e.map.Cart := e.actor_cart

lemma reel_inverse [IsIso f] (e : P.Equivariant Q f) :
    Q.Equivariant P (CategoryTheory.inv f) := by
  have k {A} (x : Y A) : f.app ((CategoryTheory.inv f).app x) = x :=
    congrArg (·.app x) (IsIso.inv_hom_id f)
  refine equivariant_mk (fun x => (e.inputs _).symm.trans (congrArg _ (k x))) ?_
  intro A a x h
  refine (Space.mono_iff_injective f).mp inferInstance _ ?_
  rw [k,e.act]
  exact Q.act_congr rfl (k x).symm

end Reframe.Equivariant

variable [ChartedAPI R.k] [GD.TileAPI R.k] [AmpleAPI] [LandAPI S] [ScanAPI R]

lemma Reed.Valid.floor {r : Reed S} (h : r.Valid) (b : S.Bright r.level) :
    r.act.gd.Floor := by
  have u := ScanAPI.layer h
  have p := b.2 u le_rfl
  have f : r.layer.spAct.gd.Floor :=
    ⟨u.habit.chart_sp,(LandAPI.fresh _).toAiry,p.tiled,LandAPI.flat _⟩
  exact f.affine_cart r.openDry_equivariant.reel_inverse.reed_cart h.chart
    (FiniteMap.of_isIso _).affine

lemma Shape.Bright.floor [CourtyardAPI R.k] {l : ℕ} (h : S.Bright l) : (S.gd l).Floor := by
  let r : Reed S := ⟨l,S.atlas l,𝟙 _,_,Reframe.equivariant_id _⟩
  have u : r.Valid := ⟨(S.atlas_pqp l).charted,fun _ _ p => p.etale⟩
  exact u.floor h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
