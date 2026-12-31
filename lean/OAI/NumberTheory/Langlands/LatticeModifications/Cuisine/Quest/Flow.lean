module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bounty

/-!
# Bloom and ground sampling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Emission Tide Filter Stereo
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- On-ground mintage at a common arity. -/
structure Bloom {t : Twin} (σ : Strait t) (m : S.Records)
    (r : Recipe U (x.lamp m) Z) (n : ℕ) : Prop where
  live : Live (m.station U t.face) r σ.Wide
  left : BareMint (m.station U t.face) (m.station U t.fx) (x.viewer m) r σ.Wide n
  right : BareMint (m.station U t.face) (m.station U t.fy) (x.viewer m) r σ.Wide n

/-- Variant of `LowSample`: rows may lack renewal, but have mintage. -/
def LowSampleMint :=
  ∀ {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
      {π : (W.bind V).Reindex U}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ τ : Strait t}
      {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}
      {n : ℕ},
    Function.Bijective π →
    Ready U p s t m →
    (∀ᶠ j in W.f, Ready (V j) (rowButtons π p j) s t (rowRecords π m j)) →
    σ.Zone τ →
    Level σ m r → (∀ᶠ j in W.f, Bloom σ (rowRecords π m j) (r' j) n) →
    SampleCross π x t.face m (Both W τ.Wide) r r' →
    SampleCross π x t.face m (Both W σ.Wide) r r'

class KitFlow : Prop where
  bounty {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ : Strait t}
      {r : Recipe U (x.lamp m) Z} {n : ℕ} :
    Ready U p s t m → σ.Sound → Bloom σ m r n →
      r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fx) ∧
      r.Bountiful (m.station U t.face) (x.viewer m) σ.Wide (m.station U t.fy)
  sampled : LowSampleMint

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
