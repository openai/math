module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Shrine
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OverGeometry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.AnnualPrep
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Sanctuary
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.LitProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverInk
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Mooring

/-!
# Installing the upstairs city
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab Mint WT
variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {a l : ℕ}

variable {E : A.Edition σ} {H : A.Heat}

private lemma over_ready_all [ScanAPI R] (b : A.Body) (hv : H.Valid)
    (s : E.Sends H) (le : A.floor ≤ l) (mi : H.min ≤ l)
    (i : R.I) (a : ℕ) (k : 1 ≤ l) (α : Type) [Finite α] :
    (overTown E H i a k α).cabinet.Ready := by
  apply Annual.ready
  · intro y
    exact over_ready b hv s (le.trans y.2.2) (mi.trans y.2.2)
  · intro _ _ x _ f
    exact ⟨⟨_,x.2.trans f⟩,rfl⟩
  · intro _ _ _ x y f t
    exact (over_swivel b hv _ (X := x) (Y := y) f t).transform

private lemma over_hits (E : A.Edition σ) (H : A.Heat)
    (i : R.I) (a : ℕ) (k : 1 ≤ l) (α : Type) [Finite α] :
    (overTown E H i a k α).Hits := by
  intro y X p hp
  have m := (over_view X).obj
  erw [← m, ptMap_comp]
  exact hp

omit [ReelBase R] in
private lemma coast [LandAPI S] {O : Layer S} (X : A.Cell O) : X.farm.Coast where
  chart := X.nice.charted
  airy := (LandAPI.fresh X.M.act).toAiry
  flat := LandAPI.flat X.M.act
  cart := actor_cart X.M.equivariant_spIncl
  closed := X.nice.layer.habit.closed.pb_fst X.M.map

open Mooring in
theorem overAPI [ChartedAPI R.k] [∀ S : Shape R, LandAPI S] [Subsingleton R.I] [GlowAPI R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [R.Valid]
    [TempleReel R] [GD.TempleAPI R.k] :
    OverAPI R where
  city := by
    intro _ _ _ _ _ _ b v hv s i a _ k le mi bright α _
    have r := over_ready_all b hv s le mi i a k α
    exact ⟨Annual.wealthy _ b bright r (over_hits _ _ i a k α) v, Annual.lit_valid b _ v r⟩
  post := by
    intro _ _ _ _ _ _ b v hv s _ _ _ _ _ le mi _ _
    exact Street.post_valid b v (over_ready b hv s le mi)
  backed := by
    intro _ _ _ _ H D i _ _ k α _ hv
    constructor
    · intro y X
      refine ⟨D.total X.2, ?_, D.total_vertical X.2⟩
      have e := D.projToTwist_stamp X.2 (.down (y.2.1.reed i α)) (k.trans y.2.2)
      erw [e]
      exact .refl _
    · rintro _ _ _ _ ⟨_,_,f,_,rfl⟩
      exact ⟨f.farmMap,rfl⟩
    · intro y X
      exact coast X.1
    · intro x y e X
      let r := y.2.1.reed i α
      have k' : 1 ≤ r.level := k.trans y.2.2
      have h := X.1.nice.layer
      let N := ambient H.M r k'
      have v : N.Valid := Mooring.valid _ _ _ hv.polarized.toValid h
      refine ⟨_, N.gd, _, _, (incl_eqv H.M r k').map, (transfer_eqv k' X.2).map, drape r k' D,
        v.charted, (LandAPI.fresh N.act).toAiry, LandAPI.flat N.act, actor_cart _,
        incl_closed H.M r k' h, ?_, Mooring.supp r k' h D, ?_, (together k' X.2).transform,
        preimage k' X.2⟩
      · erw [incl_range H.M r k' h, compl_compl]
        exact v.dense
      · have eq := D.spiral_pull (x.2.1.down y.2.1 e i α) (k.trans x.2.2) k'
        erw [Mooring.restrict r k' D, eq]
        exact .refl _
  straight := by
    intro _ _ _ _ _ _ _ _ b v s _ u _ _ h i k mi α _
    exact (rise_walkway b v s u h i k mi α).rails.permits
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
