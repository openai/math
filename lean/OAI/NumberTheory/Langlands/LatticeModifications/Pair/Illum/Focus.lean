module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Objective
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding.RankVia
public import OAI.NumberTheory.Langlands.Stock.Step

/-! # Viewer readings, independent of spotlight and eye selection -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

namespace Starlight
variable (f : Starlight) (U : UFrame I)

abbrev A := (U.ranked (fun _ => f.H)).cat
abbrev E := (U.ranked (fun _ => f.W.C)).cat

abbrev see : AF (f.A U) (f.E U) :=
  Stock.Step.functor U _ (fun _ => f.scale)
abbrev via := (f.binding I).via U (fun _ => f.scale)

end Starlight

abbrev coinEye (O : Objective (f.years I) U F m) (l : O.fol.Liner (f.setting U)) :
    O.fol.studio.Gauge O.L O.c (Heart.step U (f.setting U).H) :=
  ⟨l.view,Heart.coin _⟩

structure Focus (O : Objective (f.years I) U F m) where
  l : O.fol.Liner (f.setting U)
  ready : (coinEye O l).Ready

namespace Focus
variable (g : Focus O)

abbrev gauge := coinEye O g.l
abbrev Γ (p : O.Token) : AF O.C.ac (f.E U) := g.gauge.Γ p

abbrev full (x : O.Seed) (p : O.Token) (h : O.fol.roll.live x p) : f.A U :=
  f.via U (g.l.wire x p h)

/-- On arbitrary live seeds, calibration readout in the ambient wire. -/
def frame (x : O.Seed) (p : O.Token) (h : O.fol.roll.live x p) :
    Mor (g.Γ p (O.gen.obj x)) (f.see U (g.full x p h)) :=
  (g.ready.snap x p h).hom ≫ₐ g.l.row x p h

variable {a : O.Scope}
abbrev ambient (i : a.Eye) := g.full O.root i.p i.live
abbrev col (i : a.Eye) := g.frame O.root i.p i.live

def Sharp := g.l.Tracks

variable {g}

lemma mono (v : g.Sharp) (x p h) : (g.frame x p h).Monic := by
  obtain ⟨r,e⟩ := v.split x p h
  unfold frame
  refine (IsoA.hom_monic _).seq (Mor.monic_of_cancel fun i j eq => ?_)
  have k := congrArg (· ≫ₐ r) eq
  dsimp only at k
  erw [Mor.seq_assoc i, Mor.seq_assoc j, e, Mor.seq_aid, Mor.seq_aid] at k
  exact k

lemma ray (v : g.Sharp) (x) {p q : O.Token} (f' : Quiver.Hom p q) (hp hq) :
    (g.gauge.beam f').app _ ≫ₐ g.frame x q hq =
      g.frame x p hp ≫ₐ g.l.read hp hq (O.fol.ray x f') := by
  unfold frame
  erw [← Mor.seq_assoc,g.ready.beam x _ hp hq, Mor.seq_assoc,v.ray x _ hp hq,← Mor.seq_assoc]
  rfl

lemma stroke (v : g.Sharp) {x y : O.Seed} (d : O.fol.seeds.edge x y) (p hx hy) :
    (g.Γ p).map (O.gen.map d) ≫ₐ g.frame y p hy =
      g.frame x p hx ≫ₐ g.l.read hx hy (O.fol.stroke d p) := by
  unfold frame
  erw [← Mor.seq_assoc,g.ready.edge d _ hx hy,Mor.seq_assoc,v.stroke d p hx hy,← Mor.seq_assoc]
  rfl


end Focus

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
