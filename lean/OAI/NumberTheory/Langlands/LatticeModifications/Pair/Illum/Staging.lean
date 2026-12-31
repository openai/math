module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Actors
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts

import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
/-!
# Ready proofs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Tide Salaire
variable [CoreLaw] [CastLaw]

class DayClub : Prop where
  crew {I : Type} [Serre.Available.{0}] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {F : Face} {s m} :
    Primed U p s F m → ∃ c : Crew (f.press m) Idle, c.Sound ((f.years I).edict m U F) True

theorem dayActor [DayClub] [DayLaw] : DayActor where
  ready b up hi re := by
    obtain ⟨_, age⟩ := re.age
    have movie := (CoreLaw.day hi age _).movie b
    have v := age.prod.valid
    refine ⟨⟨_,v⟩,movie,?_,⟨_,b.cashier.valid movie.sharp v⟩,up,DayClub.crew re⟩
    obtain ⟨_,_,w⟩ := re.staff.exists_vol
    exact ⟨_,_,Payee.bare_canopy re.staff w _⟩

theorem nightActor [KeystoneLaw] [XP.Service] [Metered] : NightActor where
  ready b up hi re back := by
    have movie := (CoreLaw.night hi back _).movie b
    have v := back.life.polished.toProduction.valid
    obtain ⟨_,q,_⟩ := Metered.coupon (b := b) hi re back
    exact ⟨⟨_,v⟩, movie, ⟨_,_,q.canopy⟩, ⟨_,b.cashier.valid movie.sharp v⟩, up,
      _, (KeystoneLaw.kept back.life.keystone).flat⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
