module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Icing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trundle

/-!
# Polarization on crossing model
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}

def Hdr.glaze (h : r.Hdr A) (a : r.Mix) : EPicR h.M.special.gd :=
  h.M.special.hrz a.1 + h.price (a.2 ∘ r.perm)

lemma Hdr.glaze_cell {h : r.Hdr A} {O : Layer S} {X : A.Cell O}
    (hx : h.On X) (a : r.Mix) :
    EPicR.pull hx.map.special.gdMap (h.glaze a) =
      X.farm.special.hrz a.1 + h.right X hx (a.2 ∘ r.perm) := by
  rw [Hdr.glaze,map_add,hx.map.special.pull_hrz le_rfl,h.right_eq]
  rfl

namespace Roll.Wake

variable {B : Ordnance r.dst} {f : r.Flame A} {l l' m : ℕ} {k : S.Fits m l}
  {p : r.Roll A f.M B l l'} {k' : r.dst.Fits m l'}
  (w : p.Wake f.stamp k k')

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]
  (b : Recipe r)
  [Nonempty r.Hot]

lemma glaze (fair : p.Fair f) (a : r.Mix) :
    linePull w.tab (b.cream k a) =
      linePull p.back.special.gdMap (f.glaze a) := by
  rw [Hdr.glaze,map_add,Recipe.cream,← linePull_trans,Recipe.base,map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← linePull_trans]
    have h := frost_pull (F := w.soak.trans (r.reed m).dryMap)
      (F' := p.spool.special.baseMap.trans (S.bridgeMap k)) w.soak_dry
    refine (DFunLike.congr_fun h _).trans ?_
    erw [linePull_trans]
    refine (congrArg (linePull p.spool.special.baseMap) (b.old.melt k a.1)).trans ?_
    exact ((p.back.special.pull_hrz le_rfl _).trans
      ((p.spool.special.hrz_eq (k.thick.trans k.le) _).trans (p.spool.special.pull_low ..))).symm
  · apply restrict_detects p.arch.gate_surj
    refine Eq.trans ?_ (fair.horizon (k'.thick.trans k'.le) _).symm
    change linePull p.berth (linePull w.soak _) = _
    rw [← linePull_trans,← linePull_trans]
    have h := frost_pull (F := (p.berth.trans w.soak).trans (r.pours.pipe m))
      (F' := p.right.trans (r.dst.bridgeMap k')) (w.blend fair.toLit)
    rw [h,linePull_trans,b.new.melt k']
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
