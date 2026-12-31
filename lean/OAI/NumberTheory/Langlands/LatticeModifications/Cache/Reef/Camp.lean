module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Border

/-!
# Camp at a sample border

Bundles the conclusions on widths, ticks and dues needed to
activate invoice sampling and obtain both fatness and the mooring
solution for X and Y leases.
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

open Stand

variable (l : Aglet I)

/-- Paired literal moons. -/
structure Spring : Prop where
  moon : h.Moon l
  rows : ∀ᶠ i in W.f, (slice π h i).Moon (replay π l i)

abbrev carts i := (slice π h i).cart σ (rs i) Ω (replay π l i)

abbrev Nut := (h.ex.clips π t.fx m).Clip

section
variable {π h}

abbrev nut (v : Nut π h) : h.seed := ⟨_,v.grown⟩
abbrev Shell (v : Nut π h) i :=
  (slice π h i).hedgeX.Grown (v.grain.retake (π.piece i) (v.width i))
abbrev nuts (v : Nut π h) i (a : Shell v i) : (slice π h i).seed := ⟨_,a⟩

abbrev labels (v : Nut π h) (u : h.tX.Packet) (w : h.tY.Packet) (i : L) : Qty :=
  v.width i + u.val.tag.width + (l.width + w.val.tag.width)

end

structure Market (q : Tracer x π m) (d : Ink x π m) : Prop where
  complete : LengthComplete (coeff x U m).C
  assembled l (v : h.seed) u w : Spring π h l →
    (h.cart σ r Ω l).HotX v u → (h.cart σ r Ω l).HotY w →
    (due x U m r Ω ((h.cart σ r Ω l).label v u w)
      ((h.cart σ r Ω l).joint v u w)).Assembled Ω
  highX l (v : h.seed) : Spring π h l →
    ∀ᶠ z in atTop, ∀ u, h.tX.label u = z → (h.cart σ r Ω l).HotX v u
  highY l : Spring π h l →
    ∀ᶠ z in atTop, ∀ w, h.tY.label w = z → (h.cart σ r Ω l).HotY w
  steady l (v : Nut π h) u : Spring π h l →
    (h.cart σ r Ω l).HotX (nut v) u →
    ∀ᶠ i in W.f, ∀ a e, (carts π h σ rs Ω l i).HotX (nuts v i a) (retick u i e)
  paid l (v : Nut π h) u w : Spring π h l →
    (h.cart σ r Ω l).HotX (nut v) u → (h.cart σ r Ω l).HotY w →
    (∀ᶠ i in W.f, Lasts π u i) → (∀ᶠ i in W.f, Lasts π w i) →
    PaidUp Ω r ((h.cart σ r Ω l).label (nut v) u w)
      ((h.cart σ r Ω l).joint (nut v) u w)
      q d rs (labels l v u w)

structure Camp where
  q : Tracer x π m
  d : Ink x π m
  mx : Mirror (x := h.ex) t.fx q d
  my : Mirror (x := h.ey) t.fy q d
  market : Market π h σ r rs Ω q d

class CampLaw : Prop where
  camp
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {π : (W.bind Z).Reindex U} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {s : ℕ → ℕ} {σ : Tide.Strait t} {r : Recipe U (x.lamp m) M}
    {rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M} {Ω : M}
    (b : Border π h p s σ r rs Ω) :
    Nonempty (Camp π h σ r rs Ω)

variable {π h σ r rs Ω l}
    (c : Camp π h σ r rs Ω) (g : Spring π h l)
include g

-- Through defeq seams across both axes.
set_option backward.isDefEq.lazyProjDelta false

variable {v : h.seed}

theorem Camp.fatY {u R} (hot : (h.cart σ r Ω l).HotX v u)
    (lease : (h.cart σ r Ω l).LeaseY v u R) :
    c.my.Fat Ω R := by
  apply (c.market.highY l g).mono
  intro z hz
  have hw := hz _ (c.my.label z)
  exact c.my.rich (lease.earns _ hw) c.market.complete
    (c.market.assembled _ _ _ _ g hot hw)

theorem Camp.fatX {w R} (hot : (h.cart σ r Ω l).HotY w)
    (lease : (h.cart σ r Ω l).LeaseX v w R) :
    c.mx.Fat Ω R := by
  apply (c.market.highX l v g).mono
  intro z hz
  have hu := hz _ (c.mx.label z)
  exact c.mx.rich (lease.earns _ hu) c.market.complete
    (c.market.assembled _ _ _ _ g hu hot)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
