module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Spools
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines

/-! # Scroll: billing at an aperture within a renewal window -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open PIT Supply Wall Cache Emission Peak Rees Teller Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {q : Nat.Primes} {l : S.Scope q} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {C : Ac.{0}} [Tensor C] {T : Theme I}
    {x : Years C T} {U : UFrame I} {m : T.Records} {p : x.Wide}

variable (v : Van U m (x.wide p m).lamp P)
variable (j : Jubilee P)
variable (h : Perch x U P.X P.Y m)

open Cuisine

structure Scroll (v : Van U m (x.wide p m).lamp P) (j : Jubilee P)
    (h : Perch x U P.X P.Y m) where
  aperture : ℚ
  shore : ℚ
  βx : Tide.Bay P.X
  βy : Tide.Bay P.Y
  curtain : Quest.CurtainFor v.cab
  moon : Aglet I

variable {v j h} (w : Scroll v j h)

namespace Scroll

abbrev margin := (j.L.C + 1) * w.shore

variable [Serre.Available.{0}]

abbrev cart : Trolley h (Worth.Mask S) :=
  ⟨Cache.Open w.βx, Cache.Open w.βy,
    Quest.recipe v.cab w.curtain w.aperture, j.Ω, w.moon⟩

end Scroll
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
