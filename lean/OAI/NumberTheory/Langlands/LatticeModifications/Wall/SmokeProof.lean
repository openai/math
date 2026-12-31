module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmokeAPI.Smoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Steam
public import OAI.NumberTheory.Langlands.OpticAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Chute
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-! # Detection on slots -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

private def relativeAction {k : Type} [CommRing k]
    {X Y Z : Space k} {G : GD X}
    {f : Y ⟶ X} {g : Z ⟶ X} {j : Z ⟶ Y}
    {P : G.Action f} {Q : G.Action g} (h : Q.Equivariant P (GD.refl G) j) :
    P.gd.Action j where
  act a z e := Q.act a.val.1 z (a.2.trans ((congrArg f.app e).trans (h.over z)))
  app_act _ _ e := (h.act ..).trans (P.act_congr rfl e.symm)
  act_map _ _ _ _ := Q.act_map ..
  act_id _ _ _ := Q.act_id ..
  act_comp a b _ e _ := Q.act_comp _ _ _ (P.link a b e) _


public lemma smokeProof (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    [Orientation R.k] [FlatCyclesAPI R.k] [ChowModelAPI R.k]
    [ChowPointAPI R.k] [FiberDimAPI] [ChartDimAPI R.k] [AngleLaw R]
    [PairProper R.p R.k R.n R.E] [CrossWind R.p R.k R.n R.E]
    [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ArenaLaws R] [TrimOrientLaws R]
    [JetAcyclic R.p R.k R.n R.E] [GrassChowAPI R.k] [FlatAPI R.k]
    (boulevard : ∀ S : Shape R, S.Boulevard) :
    SmokeAPI R where
  glass {S r} z {m l} _ _ k {Z i g} s {α β} ha hb image := by
    have := boulevard S
    refine S.steam k (θ := S.footOrient m) ?_
      (((pair.fst_proper ..).base (uGear.core_isPullback ..)).base (pb.isPullback ..)).rep
      ((relativeAction (uGear.equivariant_fst R.p R.k R.σ (z.roomOld m) (z.roomNew m))).pull
        (z.chuteMap m))
      (z.draft m) s ha hb image
    simpa [sub_eq_add_neg] using TrimOrientLaws.foot S m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
