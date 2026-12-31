module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Blow
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Bind
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Ledger
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Metal
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Press
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival

/-! # Year assembly -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG Supply Pair.Illum Tale

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {c : Seal.Mode}
    {d : Dress f U F c} {e : Spool f U}
    {s : d.gauge.Ready} (k : d.Shot e s)

local notation "q" => d.prompt e k.bound s

private lemma inner (z) : d.O.scene.Inner c (k.showpiece.actor z) :=
  access (fun _ h => k.billboard.choose_spec.revel.factor z h)

variable [DayLaw] [CastLaw]

omit [Db.Law] in
private lemma backdrop (a : d.Age) :
    d.O.fol.bill.Setup ∧ ∃ b, d.O.fol.studio.Valid F.cone b := by
  obtain ⟨_,_,_,h⟩ := a
  exact ⟨h.prod.toSetup,_,h.prod.valid⟩

private lemma paper (a : d.Age) : Paper k.cue where
  plays := k.plays
  row x p h :=
    (s.snap x p h).hom_isIso.seq
      ((d.rowIso k.bound x p h).hom_isIso.seq ((q).c.tie _).hom_isIso)
  full _ _ u := e.step.stock.stored.supports_top u
  high := (backdrop a).2.choose_spec.tail

variable [CanvasLaw]

omit [Db.Law] in
private lemma acoustic (a : d.Age) : d.O.scene.Acoustic c :=
  (backdrop a).2.choose_spec.acoustic c

private lemma bundle [PIT.Rollout.Tools] (a : d.Age) : Bundle k where
  track :=
    let h := k.billboard.choose_spec
    ⟨⟨_,h.coherent,h.factor,h.H0.some⟩⟩
  thin z := metal (Heart.step U (f.setting U).H).C z.play z.factor
  gesture := (paper k a).gesture
  go _ := press (acoustic a) (inner k) (paper k a)
  native z := by
    obtain ⟨b,_,v⟩ := backdrop a
    have p := paper k a
    exact readout (press (acoustic a) (inner k) p (p.ready b v) z)

public lemma ball [PIT.Rollout.Tools] : Ball f U F c where
  bundle {_} a {_ _} k := bundle k a
  twine {_ d'} a a' {v _ _ _ k k'} _ h :=
    bind _ _ (acoustic a) (acoustic (d := d') a') (inner k) (inner (d := d') k')
      (fun x z => ⟨_,⟨((paper k a).gesture x z).some.hop.symm⟩⟩) v.shows h

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
