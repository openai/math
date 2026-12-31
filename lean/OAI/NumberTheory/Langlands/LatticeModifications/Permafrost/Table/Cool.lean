module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance

public import OAI.NumberTheory.Langlands.Stock.Inert

/-! # Unary eligibility in the game -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l₀ : S.Scope p₀} {g : Rise l₀ Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}]

structure OK (T : Table g f U) : Prop where
  ci : U.CI
  inert : f.W.Inert
  ready : Cuisine.Tide.Ready U T.buttons T.s T.t T.recd
  up : T.c.up
  sound : T.σ.Sound
  aperture : 0 < T.a
  pos : 0 < T.m
  rates : T.rates.OK T.m
  area : ∀ Ω, 0 ≤ T.area Ω
  lightX : T.F.light T.s = T.m + T.m
  lightY : T.G.light T.s = T.m + T.m
  calories : Cuisine.Calories (T.recd.station U T.G) ((f.years I).lamp T.recd) T.unary

structure Sky.Cool {T : Table g f U} (H : T.Sky) : Prop extends OK T where
  backedX : H.x.k.Backed U T.F T.a T.recd T.buttons T.s
  someY : ∃ p, H.y p
  backedY {p} : H.y p → p.k.Backed U T.G T.a T.recd T.buttons T.s
  brilliance {p} : H.y p → XP.Brilliance p.k U T.G T.a T.recd (T.G.light T.s) (T.fare p)
  quoin {p q} : H.y p → H.y q → q.v.Sub p.v →
    ∀ w z, XP.Live T.G T.a w z → 0 < z → XP.Quoin p.k q.k U T.G T.recd w z z

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
