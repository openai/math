module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting

/-!
# Positive earnings through a shooting

Provenance criterion `Vigil.Authorized`. Zoom-wise receipts of annual pay.

“Physical” in this file means through the spark's native paper
(before amplitude); actual arithmetic identification in the intended
scenario is a separate obligation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

structure Vigil (x : Tape P D) (U : UFrame I) (y : ℕ → S.QuakeShape) where
  a : Shooting x U y
  H : Fleet R p
  g : Face
  Z : Finset ℕ
  σ : Type
  G : Legend l y Z σ
  t : Terrain l y
  lit : a.run.Lit

namespace Vigil
variable (v : Vigil x U y)

abbrev year := v.a.year
abbrev W := v.a.W
abbrev k := v.a.series
abbrev fuel := v.H.ore S
abbrev gear (j : I) := (P.win.locker (v.a.e j)).gear
abbrev s₀ := v.a.station v.g
abbrev q := v.a.period v.H v.g v.G v.t v.lit
abbrev annual := v.q.annual
abbrev Fee := v.G.O.Fee

/-- Warrants for badges. -/
abbrev ok (i : I) := payOK v.g (v.a.d.tray i)

section Epoch
variable (V : UFrame I) (A : Badges)

abbrev wallet := Spark.wallet v.k V v.a.T v.fuel v.G A
abbrev Strip := ∀ j, Paper v.k A j

/-- Actual pose offers: price r at G.loc. -/
def list (r : v.Fee) := field V v.k v.a.T v.fuel A fun _ x => r (v.G.loc x)

/-- Physical B, before any amplitude factors.
Lives in the zoom regime V; envelope at the actual prices. -/
structure Page (h : ℝ) (r : v.Fee) (B : v.Strip A) : Prop where
  genuine : (v.list V A r).Envelope B
  inside : B ≤ native v.k A
  ceiling (j : I) : B j ≤ Depths.K h _

/-- Low pull inside the native window. -/
def low (B : v.Strip A) : v.Strip A :=
  fun j => native v.k A j ⊓ (tau v.W _).pull (B j)

/-- Post the transported dual on the gear's ordinary wire. -/
def issue (B : v.Strip A) : Epic.Plate v.gear (fun j => (v.a.b j).v A) :=
  fun j => (v.gear j).c.map ((v.k j).send A) (dual v.k A B j)

end Epoch

/-- Ready copy supply, depending on the zoom regime V. -/
abbrev Copy := UFrame I → ∀ A, v.Strip A

def Ready (h : ℝ) (r : v.Fee) (d : v.Copy) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    v.Page (v.year i) A h r (d (v.year i) A)

abbrev machine := v.a.run.years.machine v.a.m

def lower (d : v.Copy) : v.Copy :=
  fun V A => v.low A (d V A)

/-- Physical delivery to all tokens, at their own year. -/
def display (d : v.Copy) : v.a.h.Panel :=
  fun j (b : Tokens) =>
    reseat (g := v.gear j) (v.machine.V j b)
      (v.issue b.pay (d (v.year j) b.pay) j)

def raw (d : v.Copy) : PIT.Plate v.a.lamps :=
  (v.display d).screen

/-- Qualified: b.pay is in the earning roster and wire alignment holds. -/
structure Seen (i : I) (b : Tokens) : Prop where
  enrolled : v.ok i b.pay
  wire : v.machine.V i b = (v.a.b i).v b.pay

/-- d_A for positive marker. -/
def dA (A : Badges) (i : I) :=
  (v.a.T i).unit v.fuel.gears (A.withZoom (v.a.z i))

/-- Marker currency aligned. -/
def Numbered (i : I) (A : Badges) (m : Marker) : Prop :=
  (v.s₀.s i).unit m = ((v.k i).stamp A).factor * v.dA A i

section ZoomPoint

variable (i j : I)

/-- General conditions at a zoom point j in year i. -/
structure Backed (h : ℝ) : Prop where
  same : v.year j = v.year i
  wide : h + v.W ≤ (v.gear j).c.W
  width : (v.a.h j).width = v.W
  sleeve : Sleeve (v.a.h j)
  sal {X} (B : (v.gear j).c.Cut X) : (v.a.h j).sal B
  sparks : (v.k j).Good v.fuel (v.a.mask i)
  bands {A} : v.ok j A → v.ok i A

/-- Width-W delivery on the actual word slot. -/
structure Delivered (A : Badges) (B : v.Strip A) (h : ℝ) : Prop where
  high : pre v.k A (v.issue A B) j = dual v.k A B j
  low : pre v.k A (v.issue A (v.low A B)) j = dual v.k A (v.low A B) j
  keeps : Depths.D h _ ≤ v.issue A B j
  width : v.issue A (v.low A B) j = (tau v.W _).push (v.issue A B j)

/-- Delivery identifiable on token b through this year (with exact width
normalization at aligned markers). -/
structure Paid (b : Tokens) (d : v.Copy) : Prop where
  tag : v.ok i b.pay
  screen (d' : v.Copy) : Sync (v.a.lamps j).Cut ((v.raw d').cut j b)
    ((v.a.h j).showCut (v.issue b.pay (d' (v.year i) b.pay) j))
  width : (v.raw (v.lower d)).cut j b =
    ((v.a.lamps j).τ.app _).push ((v.raw d).cut j b)
  amount (m : Marker) : v.Numbered j b.pay m →
    let B := d (v.year i) b.pay
    (v.a.lamps j).ν (((v.raw d).cut j b).defect ((v.raw (v.lower d)).cut j b)) /
        (v.s₀.s j).unit m =
      gap (v.low b.pay B j) (B j) / (v.W * v.dA b.pay j)

end ZoomPoint

/-- Zoomwise delivery at these prices. -/
def Rolls (h : ℝ) (r : v.Fee) (d : v.Copy) : Prop :=
  ∀ᶠ i in U.f,
    (∀ A, v.ok i A → v.Page (v.year i) A h r (d (v.year i) A)) ∧
    ∀ᶠ j in (v.year i).f,
      v.Backed i j h ∧
      (∀ A, v.ok i A → v.Delivered j A (d (v.year i) A) h) ∧
      (∀ b, v.Seen j b → v.Paid i j b d)

/-- Both inequalities at ordinary marks. -/
def Like (P Q : PIT.Plate v.a.lamps) : Prop :=
  ∀ x, PIT.OrdLE v.s₀ x P Q ∧ PIT.OrdLE v.s₀ x Q P

/-- Range of fees under consideration. -/
def Bounded (h : ℝ) (r : v.Fee) : Prop :=
  0 ≤ h ∧ 0 ≤ r ∧ ∀ x, r x ≤ h

/-- Positive provenance certificate.

* Physical delivery, page-by-page from sparse pose offers
  (`Ready` / `Rolls`).
* Annual plates hi/lo at a fee r literally represented by
  any such delivery at r, at all ordinary marks, modulo negligible
  cost (`Like`). These statements also give rates on the
  delivered layers (high physical page B vs its low `low`,
  shifted inside the native window).
* The booklet sticker itself settles on all year earnings
  at actual prices (`Settles`), even comparing on unmarked words.
-/
structure Authorized : Prop where
  pos : 0 < v.W
  seen (A m x) : PIT.OrdMark v.s₀ x A m →
    ∀ᶠ i in U.f, v.Seen i (A i) ∧ v.Numbered i (A i).pay (m i)
  exists_ready {h r} : v.Bounded h r → ∃ d, v.Ready h r d
  rolls {h r d} : v.Bounded h r → v.Ready h r d → v.Rolls h r d
  hi {h r d} : v.Bounded h r → v.Ready h r d →
    v.Like (v.annual.plate 0 r) (v.raw d)
  lo {h r d} : v.Bounded h r → v.Ready h r d →
    v.Like (v.annual.plate 0 (Pillar.addC r v.W)) (v.raw (v.lower d))
  settles {h r} : v.Bounded h r → ∀ᶠ i in U.f, ∀ A, v.ok i A →
    Settles (v.year i) v.k v.a.T v.fuel A (fun _ x => r (v.G.loc x))
      (v.q.booklet.sticker (v.year i) A r)

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
