module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Buzzer
public import OAI.NumberTheory.Langlands.LatticeModifications.Weft
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.EStamp.Part
public import OAI.NumberTheory.Langlands.AG.ChowEuler

/-!
# Universal ratio as seen from traffic, and the two wing maps
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} (c : S.Center)

abbrev landing : S.uTrim 1 ⟶ chain R.p R.k c.profile.word := S.locate 1 c.i

def aim : Set (S.uTrim 1).Pt :=
  ptMap c.landing ⁻¹' Set.range (ptMap (c.a.tileChain R.p R.k))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def hues {X} (g : X ⟶ S.uTrim 1) (i : Fin c.profile.word.length) : A X :=
  let x := chain.H R.p R.k c.profile.word i
  A.pull (g ≫ c.landing) (if (c.profile.word.get i).down then x else -x)

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]

structure Bearing : Prop where
  stable : (S.traffic 1).Stable c.aim
  fixed {X} (g : X ⟶ S.uTrim 1) (f : X ⟶ c.a.tile R.p R.k)
    (sq : IsPullback f (𝟙 _) (c.a.tileChain R.p R.k) (g ≫ c.landing)) :
    (c.a.weft R.p R.k).base sq = c.a.normal (c.hues g) 0


structure Polarizer where
  W : Space R.k
  zariski : Zariski W
  g : W ⟶ S.uTrim 1
  action : (S.traffic 1).Action g
  d : EStamp action.gd
  support : d.supp = ptMap g ⁻¹' c.aim
  excess {Y} (f : Y ⟶ c.a.tile R.p R.k) (i : Y ⟶ W)
    (sq : IsPullback f i (c.a.tileChain R.p R.k) (g ≫ c.landing))
    (j : Y ⟶ locus d.supp) (eq : j ≫ locus.incl d.supp = i) :
    ((c.a.weft R.p R.k).base sq).post j eq =
      (c.a.defect (c.hues g) (- c1 d.L.val)).thenAs (eulerOn d.stamp.sec d.supp)
        (Category.comp_id _)

namespace Latch
variable {c} {T : Trait S} {n : ℕ+}

structure Radiant (L : c.Latch T n) where
  bearing : c.Bearing
  P : c.Polarizer
  fits : S.Fits 1 L.level
  sunny : L.cloak.S.space ⟶ P.W
  over : sunny ≫ P.g = L.cloak.S.map ≫ S.run fits
  sunnyMap : L.cloak.S.gd.Map P.action.gd sunny
  arr : sunnyMap.arr ≫ P.action.map.arr =
    L.cloak.S.gdMap.arr ≫ (S.runMap fits).arr
  stamp : (P.d.pull sunnyMap).Same
    (L.cloak.e.pull (L.cloak.s_equivariant.map.trans L.M.gdSp))
  focused : Set.range (ptMap (L.cloak.Q.map ≫ S.run fits)) ⊆ c.aim

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
