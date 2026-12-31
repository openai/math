module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Ramify
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Billow
import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.SteamGreen
import OAI.NumberTheory.Langlands.AG.Ops
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic

/-!
# Pour via retagging
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch

open _root_.CategoryTheory AG Space Wall

variable {R : Roster} {S : Shape R} {A B : R.Alg} {O : Layer S} {b : Branch R.toGround}

variable {T U V : Trait S} {d : Trickle b O}
  {X : Model O T} {Y : Model O U} {Z : Model O V}
  {D : VDivR X.param} {E : VDivR Y.param} {F : VDivR Z.param}


lemma Flows.recast (g : Flows d D E) (r : Y.Recast Z) :
    Flows d D (r.fee E) :=
  g.post (fun {_} => Buff.pull r.special (r.cl E).symm) fun C z hz =>
    ⟨_, (r.param z).trans_ne hz, congrArg (fun f => f.app z) r.over,
      (r.eval C z hz _ E).symm⟩

private lemma green [LandAPI S] (v : O.Valid) (d : Trickle b O) (h : VHeight (O.param T))
    (hv : h.Verdant) : (d.steam h).Verdant :=
  d.green_of hv.regular (fun _ => VHeight.verdant_zero) <|
    hv.pull_of_atlas _ fun p => by
      obtain ⟨_,_,_,_,e,h⟩ := v.habit.normal.openImm (b.open_enter O.t) p
      exact ⟨_,_,e,h⟩

open Crewed

theorem pour [HeightModelAPI R.k] [ChartedAPI R.k] [AmpleAPI]
    [LiningAPI R] [AirAPI S] [ClimateAPI S]
    [SwayAPI S] [LandAPI S] [RecastAPI S] [VNearAPI R.k] :
    Pour S := by
  let : CutNormal R.k := ⟨fun _ n v => n.openImm v⟩
  have land : Lands S := by
    intro O v T N m h hv k
    obtain ⟨M,x,xl,hM⟩ := v.makes hv k
    exact ⟨_,x,xl,hM.polarized.represented⟩
  intro b T U N P O X c x xl D
  obtain ⟨Y,E,d,y,yl,g⟩ := ramify (b:=b) land (green x.layer) x xl D
  obtain ⟨Z,z,zl,⟨r⟩⟩ := y.retag yl U P c.tags c.prec
  exact ⟨_,_,_,z,zl,g.recast r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch
