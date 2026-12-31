module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Shuttle

/-!
# Ground sampling seam via matched unary renewals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter Tide Emission
open scoped Ac

open Stereo

variable [Serre.Available.{0}]

def LowShuttle :=
  ∀ {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
      {π : (W.bind V).Reindex U}
      {Z : Type} [GeneralizedBooleanAlgebra Z] {σ τ : Strait t}
      {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z},
    Ready U p s t m →
    (∀ᶠ j in W.f, Ready (V j) (rowButtons π p j) s t (rowRecords π m j)) →
    σ.Zone τ →
    Live (m.station U t.face) r σ.Wide →
    (∀ᶠ j in W.f, Live ((rowRecords π m j).station (V j) t.face) (r' j) σ.Wide) →
    Shuttles π x t.face m r r' σ.Wide (fun w => t.fx.Sunray w ∨ t.fy.Sunray w) →
    SampleCross π x t.face m (Both W τ.Wide) r r' →
    SampleCross π x t.face m (Both W σ.Wide) r r'

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
