module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stairs

/-!
# XP benefits at a horizontal appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch

open Filigree Wall Supply KH Filter Moray ArithmeticIntersections Arith Couture
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  {D : Daylight S} {r : Reservoir} {c : Census}
  [Serre.Available.{0}]
  {P : Pulp W} {f : Face}
  {g : Rise P.l Unit} {M : Pantry g} {K : Set S.clock.Color} {j : ℕ}
  {v : S.FanMap} {R : P.seat.Opals} {a : ℚ}

theorem stairs (h : P.Punch D r M K f j v R) (stop : P.Pier D r c)
    (fits : P.Fits) (pol : P.act.Polished) (ha : a ∈ Set.Ioo 0 (M.rate D K)) :
    P.Stairs pol f R a (M.tariff P.t f v) where
  brilliance d :=
    Pantry.Clear.brilliance h stop.ignition (d.watch stop.warrant fits) ha

variable [Reamp.{0}] {pol : P.act.Polished}
  {I : Type} {U : UFrame I} {d : Deck U} {m : (P.seat.script.theme I).Records}

theorem rank_quoin (h : P.Punch D r M K f j v R)
    {M' : Pantry g} {K' v' R'} (h' : P.Punch D r M' K' f j v' R')
    (stop : P.Pier D r c) (fits : P.Fits)
    (gust : P.Gust pol) (deck : P.RankDeck f d m)
    (toll : ∀ z, (0 : ℝ) < z → M.L.toll v z ≤ M'.L.toll v' z)
    {x z} (live : XP.Live f (M.rate D K) x z) (live' : XP.Live f (M'.rate D K') x z) :
    XP.Quoin (P.seat.lights R' I) (P.seat.lights R I) U f m x z z :=
  gust.quoin (fun e => Pantry.Clear.quoin h h' stop.ignition
    (e.watch stop.warrant fits) toll live live') deck

theorem rank_cloven [HaveLocale] (h : P.Punch D r M K f j v R)
    {v₁ v₂ R₁ R₂} (h₁ : P.Punch D r M K f j v₁ R₁) (h₂ : P.Punch D r M K f j v₂ R₂)
    (stop : P.Pier D r c) (fits : P.Fits)
    (gust : P.Gust pol) (deck : P.RankDeck f d m)
    (part : Split P.l v₁ v₂ v)
    (ha : a ∈ Set.Ioo 0 (M.rate D K))
    {x z} (live : XP.Live f a x z) :
    XP.Cloven (P.seat.lights R₁ I) (P.seat.lights R₂ I) (P.seat.lights R I) U f m x z :=
  gust.cloven (fun e => Pantry.Clear.cloven h h₁ h₂ stop.ignition
    (e.watch stop.warrant fits) part ha live) deck

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch
