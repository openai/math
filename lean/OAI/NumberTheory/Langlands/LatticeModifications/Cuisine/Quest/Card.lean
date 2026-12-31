module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Bare mintage over a sample.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Sleeve Supply Tide Filter Emission

open scoped Topology Ac

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I}
variable {U : UFrame I}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Calibration needed for sampling: good revenue, masks crossing at
**fixed widths**, and prices along mass convergence. -/
structure Story (π : (W.bind V).Reindex U) (x : Years K S)
    (m : S.Records) (F : Face)
    (r : Recipe U (x.lamp m) Z) (r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z)
    (wide : Qty → Prop) (wide' : J → Qty → Prop)
    (fee : Qty → Z → ℝ) (fee' : J → Qty → Z → ℝ) : Prop where
  flat : r.Good (m.station U F) wide fee
  rows : ∀ᶠ j in W.f,
    (V j).CI ∧ (r' j).Good (rowStation π F m j) (wide' j) (fee' j)
  steady (q : Qty) : wide q → ∀ᶠ j in W.f, wide' j q
  price (q : Qty) : wide q → ∀ z, Tendsto (fun j => fee' j q z) W.f (𝓝 (fee q z))
  cross : SampleCross π x F m (fun q qs => wide q ∧ qs = fun _ => q) r r'

/-- Age for some supplies. -/
def Past (U : UFrame I) (x : Years K S) (m : S.Records) (F : Face) :=
  ∃ b s d, x.Age U b s d F m

class StoryKit : Prop where
  sample {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {π : (W.bind V).Reindex U} {x : Years K S}
    {m : S.Records} {F G : Face}
    {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}
    {wide wide' fee fee' n} :
    Story π x m F r r' wide wide' fee fee' →
    Function.Bijective π →
    U.CI → Past U x m F → Past U x m G →
    (∀ᶠ j in W.f, BareMint (rowStation π F m j) (rowStation π G m j)
      ((rowYears π x j).viewer (rowRecords π m j)) (r' j) (wide' j) n) →
    BareMint (m.station U F) (m.station U G) (x.viewer m) r wide n

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
