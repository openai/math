module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Seawall
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample

/-!
# Sample comparison law

Here a sample is encoded as a flat frame presented by a bind. `Border`
combines Tide sampling with cache station eligibility and fee continuity
from rows to flat (just at Ω). This will allow one to carry positive lease
readings from flat to rows in the bounded ultraproduct.

`ReefLaw` asks for the resulting comparison of S and T. For S this
includes descending safety. We require literal retakings of moons on a
large set of rows; the recipe itself changes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

/-- Width pairs at which we need the sampling hypothesis. -/
def Step (W : UFrame L) (σ : Tide.Strait t) (q : Qty) (qs : L → Qty) :=
  σ.Wide q ∧ (∀ᶠ i in W.f, σ.Wide (qs i)) ∧ Approaches W t.face qs q

structure Border : Prop where
  ci : W.CI
  bij : Function.Bijective π
  listed : h.Listed p s σ r
  rows : ∀ᶠ i in W.f, (slice π h i).Listed (Tide.rowButtons π p i) s σ (rs i)
  cross : Tide.SampleCross π x t.face m (Step W σ) r rs
  fee : ∃ f, ∃ fs : L → Qty → M → ℝ,
    r.Good (m.station U t.face) σ.Wide f ∧
    (∀ᶠ i in W.f, (rs i).Good ((m.pull (π.piece i)).station (Z i) t.face) σ.Wide (fs i)) ∧
    ∀ q qs, Step W σ q qs → Tendsto (fun i => fs i (qs i) Ω) W.f (𝓝 (f q Ω))

abbrev replay (l : Aglet I) (i : L) : Aglet (H i) :=
  ⟨l.w ∘ π.piece i, l.width⟩

structure ReefLaw : Prop where
  ready [RoofLaw]
      {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
      {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {M : Type} [GeneralizedBooleanAlgebra M]
      {π : (W.bind Z).Reindex U} {h : Perch x U t.fx t.fy m}
      {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
      {rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M} {Ω : M}
      (b : Border π h p s σ r rs Ω)
      (l : Aglet I) (ls : ∀ i, Aglet (H i)) :
    h.Moon l →
    (∀ᶠ i in W.f, (slice π h i).Moon (ls i) ∧ ls i = replay π l i ∧
      ((slice π h i).cart σ (rs i) Ω (ls i)).Safe) →
    Ready (h.cart σ r Ω l) (fun i => (slice π h i).cart σ (rs i) Ω (ls i)) s

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
