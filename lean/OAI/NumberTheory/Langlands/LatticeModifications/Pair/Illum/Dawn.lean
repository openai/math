module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-! # Bare annual links -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {d : Deck U}
local notation "O" => f.bare U F m c


variable (a : (f.years I).Age U p s d F m)
include a

omit [Db.Law] in
lemma dayCabin [DayLaw] : Cabin O (F.light s) where
  ci :=
    let ⟨_,h⟩ := a.decks.nonempty
    (a.decks.valid.tempo _ h).ci
  scenic := a.scenery
  prod := a.prod

variable [DayLaw] [CastLaw]

omit [Db.Law] in
lemma airbound [Bare.Hand] : (O).fol.Bound := by
  intro x p h
  have w := (dayCabin (c:=c) a).prod.toStocked
  have y := a.clearView.capped ((O).fol.bill.plate x p.val)
    ((w.lit h).valuable le_rfl w.basic.heading)
  obtain ⟨l,hl⟩ := y
  refine ⟨l,hl.mono fun i hi => ?_⟩
  let v := ((f.years I).viewer m).lamp i
  change len _ (v.eye.eval (_)) ≤ l at hi
  rw [Bench.Eye.len_eval, show v.eye.scale = 1 from (f.binding I).fits i |>.one,
    one_mul] at hi
  exact hi


lemma dayFilms (b : StarFinder f U F m c) : b.focus.Films := by
  intro x p q d go hp hq
  unfold Focus.frame
  erw [← Mor.seq_assoc,b.focus.ready.beam x _ hp hq,
    Mor.seq_assoc (b.focus.ready.snap x p hp).hom,
    Mor.seq_assoc (b.focus.ready.snap x p hp).hom (b.focus.l.row x p hp),
    (dayCabin (c:=c) a).prod.toStocked.cast.map x go hp hq]
  apply congrArg ((b.focus.ready.snap x p hp).hom ≫ₐ ·)
  exact (f.setting U).plan.totalMap_hom ..

lemma daytime [Bare.Hand] [ProjectorLaw] (w : f.W.Inert)
    (r : Routes O (F.light s)) : Daytime f U F m c s := by
  have k := ProjectorLaw.run (dayCabin (c:=c) a)
  have t := airbound (c:=c) a
  exact {
    spool := k.spool
    routes := r
    find := ⟨⟨t,(k.start _ (StarFinder.tracks t)).some⟩⟩
    movie b := k.shoot _ w r b.sharp (dayFilms a b) ⟨b.lens⟩
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
