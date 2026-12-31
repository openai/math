module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Nocturne
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Turn.Moonturn

/-! # Moonlight via posting -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Pale
variable [XP.Service] [DayLaw]
section

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

variable {pp : (f.years I).Buttons} {s : ℕ → ℕ}
variable (g : t.Backed U F a m pp s)
include g

omit [Db.Law] in
lemma nightCabin : Cabin X₁ (F.light s) where
  ci := (dayCabin (c:=c) g.choose_spec.age).ci
  scenic := g.choose_spec.age.scenery
  prod := g.life.polished.toProduction

variable [OpenWater] [HarborCore] [Bare.Hand]

omit [Db.Law] in
lemma mono [CastLaw] : Nonempty ((X₁).fol.Monocle (t.office F a m)) :=
  ⟨⟨g.mono,(f.setting U).one,Folio.Monocle.valuable_stocked
    (nightCabin (c:=c) g).prod.toStocked le_rfl⟩⟩

variable (b : MoonFinder f U F m c t a)

omit [DayLaw] [Bare.Hand] in
lemma whole (x p h)
    (z : (show (X₁).D from Prod.snd x) + (X₁).fee p = 0) :
    (b.focus.l.row x p h).IsIso := by
  let page := (X₁).fol.bill.plate x p.val
  have v := b.glass.valuable x p h
  refine Mor.Monic.isIso (b.glass.v.monic v) (Mor.epic_iff_range.mpr ?_)
  have d : (t.office F a m).rate page false = ⊤ := by
    rw [Office.rate, show page.tag.yaw = 0 from
      (show 0 + (show (X₁).D from x.2) + (X₁).fee p = 0 by rw [zero_add]; exact z)]
    exact g.choose_spec.lit.pledge.flat.zero
  have r := g.reckons.reckons v.swarm (g.reckons.rules v).auth
  refine (b.glass.v.room v).trans ?_
  rw [Office.room, d]
  rw [← ULPlan.sub_top _ (b.glass.v.glow v)]
  exact le_antisymm
    (Viewer.low (s := m.station U F) (v := (f.years I).viewer m)
      g.choose_spec.age.lamp (b.glass.v.glow v) _ _ r.top.1)
    (Viewer.low (s := m.station U F) (v := (f.years I).viewer m)
      g.choose_spec.age.lamp (b.glass.v.glow v) _ _ r.top.2)

omit [DayLaw] in
lemma calm [Illumination] (R : f.Roll U) (x p h) :
    R.stock.ctrl.Supports ⊥ (X := b.focus.full x p h) (b.focus.l.row x p h).range := by
  let page := (X₁).fol.bill.plate x p.val
  have v := b.glass.valuable x p h
  have post := g.posts (page := page) v.live
  have k := (g.reckons.rules v).auth
  have e : (b.focus.l.row x p h).range = _ := b.glass.v.room v
  rw [e]
  exact Turn.tranquil R b.focus x p h _ (fun u => post.sends v.swarm v.swarm u k k)

end

lemma proved [OpenWater] [HarborCore] [Bare.Hand] [CastLaw] [Illumination] :
    PaleLaw where
  paid g _ := {
    cabin := nightCabin g
    mono := mono g
    admits := g.life.sent.laws.valid.toAdmits
    calm R b := calm g b R
    whole := whole g
  }

end Pale

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
