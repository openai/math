module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Staged
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Rebeats
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EchoLaw

/-!
# Wardrobe changes across repetition
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}
variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}

variable {R : Wardrobe x} {c : Seal.Mode}

/-- Common through repeats property. -/
structure Drift (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Prop extends Bell K c where
  echo {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {f : V.Reindex U} {p s F m} :
    x.Again f p s F m →
    Staged (x.scene U F m) c ((x.pull f).scene V F (m.pull f)) (.id _)
      ((x.reprise f F m).seeds F.plainHead.eff) 1 ((bareDepot K c).echo x f F m)

theorem Wardrobe.Loan.staged {m' w} (u : R.Loan U c F m G m' r w) :
    Staged (x.scene U F m) c (R.out.scene U G m') (F.route G)
      (u.includes.seeds F.plainHead.eff) r w :=
  ⟨u.passport,u.gen⟩

namespace Drift

variable (d : Drift K c)
include d

def key {f : V.Reindex U} (h : x.Again f p s F m) :
    ((x.screen U F m).key c).post ((bareDepot K c).echo x f F m).h ≅
      (((x.pull f).screen V F (m.pull f)).key c).pre ((x.encoreCore f F m).box (.id _)) :=
  Graph.Rep.isoPre (d.echo h).gen.some ((x.lot U F m).take _) ≪≫
    eqToIso (congrArg (((x.pull f).scene V F (m.pull f)).gen c).pre
      (Lot.take_box (x.encoreCore f F m) (x.reprise f F m).graph rfl (.id _)))

variable [DayLaw] [CastLaw] [CanvasLaw]

theorem loan_echo {f : V.Reindex U} {m' p' s' r' X Y}
    (h : x.Again f p s F m)
    (h' : R.out.Again f p' s' G m')
    (u : R.Loan U c F m G m' r X)
    (v : (R.pull f).Loan V c F (m.pull f) G (m'.pull f) r' Y)
    (ad : ((R.pull f).out.stage V).Admits c F G (m'.pull f)) :
    CommSq X ((bareDepot K c).echo x f F m) ((bareDepot K c).echo R.out f G m') Y := by
  refine ⟨(u.staged.trans (d.echo h')).unique ((d.echo h).trans v.staged) ?_
    h.src.ready h'.tgt.ready (h.src.bench c) (h'.tgt.bench c) ad⟩
  unfold Hedge.Includes.seeds Hedge.Reprise.seeds
  erw [Graph.Map.box_comp,Graph.Map.box_comp]
  rfl

theorem id_echo (h : x.Grown U p s F m) :
    (bareDepot K c).echo x (.id U) F m = 𝟙 _ := by
  refine (d.echo (f := .id U) ⟨h,h⟩).unique (Staged.refl _ _) ?_
    h.ready h.ready (h.bench c) (h.bench c)
    (Lab.Chart.admits _ (Route.enters_id _))
  unfold Hedge.Reprise.seeds
  exact Graph.Map.box_id

theorem comp_echo {f : V.Reindex U} {g : V'.Reindex V}
    (h : x.Again f p s F m)
    (j : (x.pull f).Again g (p.pull f) s F (m.pull f)) :
    (bareDepot K c).echo x f F m ≫ (bareDepot K c).echo (x.pull f) g F (m.pull f) =
      (bareDepot K c).echo x (f.comp g) F m := by
  refine ((d.echo h).trans (d.echo j)).unique
    (d.echo (f := f.comp g) ⟨h.src,j.tgt⟩) ?_
    h.src.ready j.tgt.ready (h.src.bench c) (j.tgt.bench c)
    (Lab.Chart.admits _ (Route.enters_id _))
  exact Graph.Map.box_comp ..

theorem chain : (bareDepot K c).ChainRules k p q s where
  comp k h h' h'' :=
    Projector.Emits.triangle (d.detects h.src h.ignited.wide) (h'.tgt.ready.seated c)
      (k.scope h.matches_calendar h'.matches_calendar)
      h'.tailwind.shares (d.emits h) (d.emits h') (d.emits h'')
  again := by
    intro I' J' U' V' f g _ _ F m n _ _ feeds h h'
    have a : x.Again f p s F m := ⟨h.src,h'.src⟩
    have b : y.Again g q s F n := ⟨h.tgt,h'.tgt⟩
    exact ((d.emits h).square (d.emits h') (d.detects h.src h.ignited.wide)
      (h'.tgt.ready.seated c)
      (h.src.bench c) (h.tgt.bench c) (h'.src.bench c) (h'.tgt.bench c)
      (Lab.Chart.admits _ (Route.enters_id _)) (d.echo a).toPassport (d.echo b).toPassport
      ((feeds.relay h.matches_calendar.accepts _ _).meld (.id _))
      (d.key a) (d.key b)).flip

end Drift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
