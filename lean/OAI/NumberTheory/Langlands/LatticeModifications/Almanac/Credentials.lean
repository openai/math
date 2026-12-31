module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Effective
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around

/-!
# Credentials of a placard

Describes the use of an era of receipts.
The placement concerns a particular joint wire, displayed in each
good epoch by a route (fixed badge word and zooms).
The credential assumes registration: at each such epoch we
recover the recipes of the placement as orders in settling point
leases, i.e., as actual receipt sales. And we need that the display
is sufficiently stocked up for a given contact patch.

`Master` says that these ingredients, plus upper investment, suffice:

* the actual gifts split and locally saturate the budget;
* if the banner admits CM access, to recover a gift it suffices
  to realize enough receipts targeting the CM nodes.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open CategoryTheory.Langlands

open Filter Anchor Link MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

/-- Relation of banner, patch, and budget density. -/
structure Fits {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    (b : Banner l a) (L : Patch l) (μ : ℝ) : Prop where
  fit : L.Fit
  shape : L.q.shape = a
  base : L.base = b.x
  arm : L.arm = b.z
  speed : L.w = b.w
  price : b.j ∈ Set.Ioc 0 L.aperture
  density : μ = L.volume b.j


section
variable {I : Type}

/-- True on the epochs of some timetable representing the era. -/
def Across (U : UFrame I) (ok : UFrame I → Prop) : Prop :=
  ∃ (J : Type) (L : UFrame J) (e : J → UFrame I), Averages L e U ∧ ∀ᶠ j in L.f, ok (e j)

lemma Across.of {J} {L : UFrame J} {e : J → UFrame I} {U} {ok : UFrame I → Prop}
    (h : Averages L e U) (g : ∀ᶠ j in L.f, ok (e j)) :
    Across U ok :=
  ⟨_,_,_,h,g⟩

lemma Across.mono {U} {a b : UFrame I → Prop}
    (t : Across U a) (h : ∀ V, a V → b V) : Across U b := by
  obtain ⟨_,_,_,he,ha⟩ := t
  exact .of he (ha.mono (fun _ hj => h _ hj))

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

namespace Placard

structure Stock (P : Placard o b T s) (V : UFrame I)
    (r : Route I) (t : Terrain l (fun _ => a))
    (L : Patch l) (d δ : ℝ) (K : Set S.clock.Color) (M : ℝ) : Prop
    extends P.Registered V r t where
  around : ∃ e, e =ᶠ[V.f] id ∧ L.Around d δ ((r.land T t).reindex e) r.A
  mild : ∀ x ∈ r.A, x.exp < 1
  colors : ∀ x ∈ r.A, t.colors x.col ∈ K
  width : (∑ x ∈ r.A, x.chip.width) ≤ M


structure Credentials (P : Placard o b T s) (U : UFrame I) (n : Cradle l a) (μ : ℝ) : Prop where
  support : n.Supports b
  stock : ∃ L, Fits b L μ ∧ ∃ d > 0, ∃ K, IsCompact K ∧ ∃ M,
    ∀ δ > 0, Across U (fun V => ∃ r t, P.Stock V r t L d δ K M)

variable (P : Placard o b T s) (U : UFrame I) (n : Cradle l a)

/-- The kiosk `k` supplies at least the coupons for one port and center
for each request (through demand at CM auxiliary `B`). -/
def Rings (Ω : Plaque S) (k : (actualTariff o T s U).Space) : Prop :=
  ∀ Ω' ≤ Ω, ∀ B, b.Nears U (n.center b (venues T) B) →
    ∀ H > 0, ∀ d g, g ∈ interior (Ω' : Set (Offset S.n F)) →
    ∃ c : b.Centers (venues T), n.Reaches b U B H c ∧
    ∃ p, b.Reads p ∧ p.Inside Ω' ∧ p.d = d ∧
      1 ∈ interior (p.U : Set (Offset S.n F)) ∧ g ∈ interior (p.V : Set (Offset S.n F)) ∧
      ∀ q : Fare, q.Fits b.j → P.coupon U ⟨p,q,c⟩ ≤ k

def Sheds : Prop :=
  ∀ Ω k, P.Rings U n Ω k → P.gift U Ω ≤ k


structure Crown (μ : ℝ) : Prop where
  native : b.Native
  footprint (d : AutoSpace S.n F) (Ω : Plaque S) {g : Offset S.n F}
      (hg : g ∈ interior (Ω : Set (Offset S.n F))) (u v : Set (Offset S.n F))
      (hu : 1 ∈ interior u) (hv : g ∈ interior v) :
    ∃ p, b.Reads p ∧ p.Inside Ω ∧ p.d = d ∧
      1 ∈ interior (p.U : Set (Offset S.n F)) ∧ g ∈ interior (p.V : Set (Offset S.n F)) ∧
      closure (p.U : Set (Offset S.n F)) ⊆ u ∧ closure (p.V : Set (Offset S.n F)) ⊆ v
  sound : ∀ᶠ i in U.f, (s i).Sound
  redeemed : P.Redeemed U μ
  width (W : I → ℝ) : (∃ c > 0, ∀ᶠ i in U.f, c ≤ W i) →
    Mask.Split (P.giftW U W) (budget μ)
  sheds : n.Bright b U (venues T) → P.Sheds U n

end Placard

omit [VelocityKit] [Serre.Available] in
/-- Availability of additional local tensor laws. -/
def Shine (o : Outpost B) : Prop :=
  ∃ _ : StarTensor o.C, Nonempty (WindowTensor o.C)

/-- Authority for the use of credentials in this donor. -/
structure Master (o : Outpost B) (l : S.Scope o.p) : Prop where
  shine : Shine o
  crown {a : S.QuakeShape} {b : Banner l a} {I : Type}
    {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI] {n μ} :
    P.Credentials U n μ → P.Invests U μ → P.Crown U n μ

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
