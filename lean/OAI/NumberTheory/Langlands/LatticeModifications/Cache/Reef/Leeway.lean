module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.Budget

/-!
# Remaining lease comparison obligation

For aligned samples and spring: the regatta of X or Y leases.
Tickets and pegged steps provided by Backing.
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

open Drape

structure Wind (t₀ : Trolley h M)
    (ts : ∀ i, Trolley (slice π h i) M) (s : ℕ → ℕ) : Prop where
  rowS (d) : RayOK s t.fx d →
    ∃ (p : Seawall.Rod h d) (a : L → Prop) (q : ∀ i, a i → Seawall.Rod (slice π h i) d),
      t₀.Bright p ∧ (∀ᶠ i in W.f, a i) ∧
      Nonempty (Regatta (slip π h)
        (((t₀.SPlane p).post (fy π h).h).pre (lands π h))
        (fun i e => (ts i).SPlane (q i e)) (lineHigh d.degree))

  rowT p : t₀.HotY p → (∀ u : L → Prop, (∀ᶠ i in W.f, u i) →
    ∀ f : ∀ i, u i → (slice π h i).tY.Packet,
      (∀ i e, Retook π p i (f i e) ∧ (ts i).HotY (f i e)) →
      ∃ (a : L → Prop) (sub : ∀ i, a i → u i),
        (∀ᶠ i in W.f, a i) ∧
        Nonempty (Regatta (slip π h)
          (((t₀.TPlane p).post (fx π h).h).pre (lands π h))
          (fun i e => (ts i).TPlane (f i (sub i e))) pointHigh))

class WindLaw : Prop where
  blows [RoofLaw]
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {π : (W.bind Z).Reindex U} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
    {rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M} {Ω : M}
    (b : Border π h p s σ r rs Ω)
    (camp : Camp π h σ r rs Ω)
    (l : Aglet I)
    (g : Spring π h l)
    (back : (h.cart σ r Ω l).Backing)
    (many : ∀ᶠ i in W.f, (carts π h σ rs Ω l i).Backing) :
    Wind π h (h.cart σ r Ω l) (carts π h σ rs Ω l) s

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
