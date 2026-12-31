module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Comet
import OAI.NumberTheory.Langlands.AG.BlowupDefect
import OAI.NumberTheory.Langlands.AG.StrongIso

/-!
# From universal to traffic-incidence

The universal nilradical excess turns into the explicit polygon
normal polynomial thanks to the return condition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}
variable {c : S.Center}

section

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

lemma tincture {X D : Space R.k} {g : X ⟶ S.uTrim 1} {i : D ⟶ X}
    {a : D ⟶ c.a.tile R.p R.k}
    (e : a ≫ c.incision = i ≫ g ≫ c.landing) :
    A.pull i ∘ c.hues g = c.a.tint R.p R.k a := by
  funext j
  unfold hues Mosaic.tint
  dsimp only [Function.comp_apply]
  rw [← A.pull_comp,← e]

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E] [Grass.API]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]

lemma luminary {D : Space R.k} {g : D ⟶ S.uTrim 1} {a : D ⟶ c.a.tile R.p R.k}
    (e : a ≫ c.incision = g ≫ c.landing) :
    c.a.WellLit R.p R.k a := by
  obtain ⟨b,rfl,_⟩ := (c.a.eye_pb R.p R.k R.σ 1).exists_lift a (g ≫ S.slot 1 c.i)
    (by rw [e,Category.assoc]; rfl)
  have lit : c.a.WellLit R.p R.k (c.a.iris _ _ R.σ 1) :=
    Mosaic.LoomFrillLaw.eye_lit c.a R.σ 1 le_rfl
  intro j
  rw [A.pull_comp,lit, ← AlgHom.coe_toRingHom,c.a.map_c]
  exact congrArg (fun x => c.a.c x j) (funext fun t => c.a.pull_tint ..)

lemma bearing_of (h : c.Seamless) (hs : (S.traffic 1).Stable c.aim) : c.Bearing := by
  refine ⟨hs, fun {X} g f sq => ?_⟩
  have e := sq.w.trans (Category.id_comp _)
  have u : c.hues g = c.a.tint R.p R.k f := by
    funext j
    unfold hues Mosaic.tint
    rw [← e]
  rw [u, ← h.fixed f (luminary e)]
  symm
  change ((c.a.weft R.p R.k).base _).base (.id_vert f) = _
  exact Op.base_base_as _ _ _ sq e (Category.comp_id _)

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Grass.API]

structure Turntable (G : c.Comet) where
  W : Space R.k
  zariski : Zariski W
  g : W ⟶ S.uTrim 1
  action : (S.traffic 1).Action g
  d : EStamp action.gd
  u : W ⟶ G.Y
  turn : u ≫ G.f = g ≫ c.landing
  stamp : d.stamp = G.d.pull u

namespace Turntable
variable {G : c.Comet} (T : Turntable G)

lemma supp : (G.d.pull T.u).sec.zeroSet = T.d.supp := by
  rw [← T.stamp,QC.Sec.zeroSet_eq,QIdeal.Stamp.nonvanishing_sec]
  rfl

lemma support : T.d.supp = ptMap T.g ⁻¹' c.aim := by
  rw [← T.supp,G.supp_base,T.turn,ptMap_comp']
  rfl

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [TileOrientationLaws R.p R.k R.n R.E] [ChernAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [OpDetectAPI R.k]
  [Mosaic.LoomFrillLaw R.p R.k R.n R.E]

def polarizer : c.Polarizer where
  W := T.W
  zariski := T.zariski
  g := T.g
  action := T.action
  d := T.d
  support := T.support
  excess f i sq j eq := by
    have sq' : IsPullback f i c.incision (T.u ≫ G.f) :=
      T.turn.symm ▸ sq
    have a := luminary (g := i ≫ T.g) (sq.w.trans (Category.assoc ..).symm)
    have b := G.trail T.u sq' a _ (tincture sq.w)
    change _ = (c.a.defect (c.hues T.g) (- c1 T.d.stamp.L)).thenAs _ _
    rw [T.stamp]
    have m := T.supp ▸ G.carries_base T.u sq'
    have jm : j = m.map := (cancel_mono (locus.incl _)).mp (eq.trans m.map_incl.symm)
    subst j
    rw [← eulerAt_map (G.d.pull T.u).L.dual.isLine _ m (le_of_eq T.supp),
      Op.thenAs_post _ _ (.id _) m.bequiv.proper (locus.proper m.closed).rep _
        _ (Category.comp_id _) eq, Op.base_congr (t := sq') _ rfl T.turn.symm,b]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Turntable
