module

public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float

/-! # Ringing in Era -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore

open DG Supply Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
    {c : Seal.Mode}

omit [Serre.Available] [Db.Law] in
private lemma ci {p s d} (a : (f.years I).Age U p s d F m) : U.CI :=
  let ⟨_,h⟩ := a.decks.nonempty
  (a.decks.valid.tempo _ h).ci

variable [API] [CastLaw]

public lemma rings {O : Objective (f.years I) U F m} {n}
    (ci : U.CI) (h : O.fol.bill.Production O.L n) :
    Rings O :=
  fun k => API.heard _ _ ci h.valid k.plays k.jitter k.billboard.choose_spec.revel

public lemma plays [DayLaw] [XP.Service] : Plays f U F m c where
  day a := rings (ci a) a.prod
  night h := rings (ci h.choose_spec.age) h.life.polished.toProduction

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
