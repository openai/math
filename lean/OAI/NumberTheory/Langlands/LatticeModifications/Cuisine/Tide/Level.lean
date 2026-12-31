module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Vocabulary shared between Solver API and its Matcher seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo
variable {J : Type}
def Both (W : UFrame J) (wide : Qty → Prop) (q : Qty) (qs : J → Qty) :=
  wide q ∧ ∀ᶠ j in W.f, wide (qs j)

structure Strait.Zone {t : Twin} (σ τ : Strait t) : Prop where
  lo : σ.Sound
  hi : τ.Sound
  covers : σ.Covers τ

variable [Serre.Available.{0}]

def Meets {I : Type} {M : Machine I} {p : Lamps M} {Z : Type}
    (s : Station I) (wide : Qty → Prop) (r r' : Recipe s.U p Z) : Prop :=
  ∀ {q a w d c}, wide q → Swell M s q a w d c → ∀ z, r.k q a z = r'.k q a z

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I}
variable {T : Theme J} {y : Years K T} {V : UFrame J}
variable {b : U.Branch V}

def Mirrors (k : Calendar x b y) (p : x.Buttons) (q : y.Buttons) :=
  ∀ᶠ i in U.f, (k.day i).Replicates (p i) q

/-- Input to the low-crossing step at an era. Unlike Active, no Switching. -/
structure Level {t : Twin} {Z : Type} [GeneralizedBooleanAlgebra Z]
    (σ : Strait t) (m : S.Records) (r : Recipe U (x.lamp m) Z) : Prop where
  live : Live (m.station U t.face) r σ.Wide
  kept : Kept σ m r

/-- High crossing already ensures low crossing through Sampling (uniform chambers). -/
def LowSample :=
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
    Level σ m r → (∀ᶠ j in W.f, Level σ (rowRecords π m j) (r' j)) →
    SampleCross π x t.face m (Both W τ.Wide) r r' →
    SampleCross π x t.face m (Both W σ.Wide) r r'

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
