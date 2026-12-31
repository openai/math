module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Sun
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Crest
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cache

/-!
# Activating the kitchen

Strengthened version of `../Lander/Reception` through Sun and Crest.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open CategoryTheory.Langlands

open Supply Vacuum Filter Costume Kiln Lander
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}

variable
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p} {τ : Crystal.Tuning}

variable [Serre.Available.{0}] [Dust.ChartKit] [SprintKit]

open Boiler FieldSetup.Scope

set_option backward.isDefEq.respectTransparency.types false in
theorem kitchen [SunKit] [Strings.CrestKit] {Pch : Legend.Patch l} (a : x.Stock H)
    (pos : 0 < S.clock.totalDim) (per : Pch.Perennial)
    (awake : H.Awake Quake.InSeason Pch τ) :
    Kitchen P (H.ore S) where
  pos := pos
  costumer := a.auth.costumer
  ready := a.auth.ready
  general := a.auth.general
  cache {_ _ face _} fit sub := by
    obtain ⟨L,reel,n,w,cov,r,v⟩ := cache per fit
    obtain ⟨mN,s⟩ := SunKit.fires awake pos w cov
    obtain ⟨D,d⟩ := Strings.CrestKit.ignite mN _ _ τ.tunes pos
    refine ⟨L,D,reel,n,?_,r sub,d.size⟩
    intro I U T t e m B tray g ht
    obtain ⟨θ,eq⟩ := v t ht
    refine ⟨θ,?_⟩
    rw [eq]
    have := g.day.ci
    have := a.member.scalar
    have f := s (B := B.shelf face)
      (m := fun i => (P.actor.chart (m i)).mill) (k := repaired x m tray e)
      ht g.day.fits.inSeason (fun _ => a.member)
      (g.morning a) (g.plugged a)
      (g.day.express pos rfl _)
      (g.fires_guest a.auth.costumer a.auth.ready a.auth.general)
      (.inr (g.wide_gear a.auth.general))
    exact ⟨⟨(d.fires le_rfl f).1,(d.fires le_rfl f).2⟩, d.bakes le_rfl f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
