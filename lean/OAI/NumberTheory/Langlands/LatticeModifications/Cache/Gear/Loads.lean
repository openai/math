module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan

/-! # Gear: packet requests -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Cuisine

open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}

/-- Positive pencil shape. -/
structure White (F : Face) (a : Lab.Stencil Unit F) : Prop where
  zero : a.origin = 0
  pos : ∀ c, 0 < a.dir () c

structure Ray (F : Face) (s : ℕ → ℕ) (L : Daylot Unit) : Prop where
  ok : L.Ok F s
  pos : ∀ c : F, 0 < L.ray () c

variable {F G : Face}

abbrev Pens (h : Perch x U F G m) (L : Daylot Unit) :=
  h.tX.Pencil L.degree (L.stencil F)

abbrev car (_ : h.Listed p s σ r) (Ω : M) (l : Aglet I) :=
  h.cart σ r Ω l

abbrev width (h : Perch x U F G m) (v : h.tY.Packet) := v.val.tag.width
abbrev total (h : Perch x U F G m) (l : Aglet I) (v : h.tY.Packet) :=
  l.width + width h v

/-- Unit hot cargo at Y. -/
structure Load (H : h.Listed p s σ r) (Ω : M) (l : Aglet I) (v : h.tY.Packet) : Prop where
  moon : h.Moon l
  hot : (car H Ω l).HotY v
  rank : h.tY.rank v = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
