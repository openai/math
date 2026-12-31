module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainWax

/-!
# Horizontal point lights

Arithmetic target/API at actual unary. An appointment unlocked by a point
fleck near a dawn on a compact palette. At a deck and along the whole price
wedge:

* XP ignition (on that palette only). In particular stretching.
* Colength quote given by point rent.
* Reading in ambient currency: the high plate pulls back, up to vanishing
  relative rank defect, to the plate of a point stamp.

`Tag` converts from a point stamp (generic cut) to a kernel seen at the
ambient currency. This is before the bill to a record; we use colengths
of these cuts. `WaxYears` accepts any stamps solving at the epochs; one may
use them to price the pullback. The activated yaw is rational.

Only actual terrains here (not lag missions, or inter-room travel).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Filter _root_.Topology Emission Supply PIT

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {K : Ac.{0}} [Tensor K]
  {E : Costumer K} {s : Script}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type}

/-- Sigils by year. Used on plain words. -/
abbrev wordAt (m : s.Record) (A : Tokens) :=
  (m.tray.base A).withZoom m.tray.badgeZoom

/-- The currency tag. -/
abbrev Tag (o : Outpost B) {l : S.Scope o.p} (P : Lander.Plate l E s) :=
  ∀ (m : s.Record) (e : ℝ) (A : Tokens),
    o.Cuts S (wordAt m A) →
    Sb ((P.actor.eye (P.win.view e)).eval (P.actor.wire (E.currency m.tray A)))

variable {o : Outpost B} {l : S.Scope o.p} {P : Lander.Plate l E s}
variable {y : ℕ → S.QuakeShape} {U : UFrame I}

/-- Epoch-level accuracy. -/
def WaxYears (d : Deck U) (T : I → Terrain l y)
    {j} (φ : Fleck (fun i => (T i).venue) j) (b : ℝ)
    {w : I → Sigils} (k : ∀ i, o.Cuts S (w i)) : Prop :=
  ∀ᶠ i in U.f, Query.Pass (d.epoch.inn i).f
    (fun n => Terrain.wax o (T n) φ.blot (φ.center n) b (w n)) k

variable (D : Daylight S)

/-- Eligibility range. -/
def Morning {p : Nat.Primes} {l : S.Scope p} (U : UFrame I)
    (T : I → Terrain l y) (g : Face)
    {j} (φ : Fleck (fun i => (T i).venue) j) (a : ℚ) : Prop :=
  0 < a ∧ g.slots = {j} ∧ (y j).Ordinary ∧
  S.clock.Native p ((y j).order false) φ.blot.w ∧
  ∃ x K R, φ.FirstLight U x ∧ Daylight.Compact p (y j) K ∧
    (∀ᶠ i in U.f, ∀ c ∈ g, (T i).colors c ∈ K) ∧
    0 < R ∧ (∀ i, R ≤ φ.blot.w i) ∧
    a < D.rate l x K * R

abbrev preHigh (m : s.Record) (e : ℝ)
    (t : XP.Torch (P.film.year e) (P.film.year e).lamp)
    (b : ℚ) (A : Tokens) :=
  ((P.actor.eye (P.win.view e)).eval.map (P.actor.bill m A)).pull (t.cut m b false A)

structure Streak (tag : Tag o P) (d : Deck U) (T : I → Terrain l y) (g : Face)
    {j} (φ : Fleck (fun i => (T i).venue) j) (a : ℚ)
    (m : (s.theme I).Records) {e : I → ℝ} (t : XP.Narrow (P.film.years e)) : Prop where
  lit : XP.Torches.LitUp t U g a m S.clock.totalDim
  joins : ∀ᶠ i in U.f, (t i).Joins g (m i) (P.buttons e i)
  rent {x b A n} : XP.Live g a x b → OrdMark (m.station U g) x A n →
    Tendsto (plateQuote (m.station U g) ⊤ ((XP.Torches.duo t g a m).hi b) A n)
      U.f (𝓝 (φ.blot.rent b))
  pre {x b A n} : XP.Live g a x b → 0 < b → OrdMark (m.station U g) x A n →
    ∀ (k : ∀ i, o.Cuts S (wordAt (m i) (A i))), WaxYears d T φ b k →
    Tendsto (fun i =>
      rdist (preHigh (P := P) (m i) (e i) (t i) b (A i))
        (tag (m i) (e i) (A i) (k i)) / (m.station U g).unit n i) U.f (𝓝 0)

variable [Serre.Available.{0}]

/-- Horizontal ignition at points of actual arithmetic campaigns. -/
structure PointLights (o : Outpost B) {l : S.Scope o.p}
    (P : Lander.Plate l E s) (tag : Tag o P) : Prop where
  settles {I : Type} {U : UFrame I} {y} {T : I → Terrain l y} {v} {z} {A : Badges}
    {j} {φ : Fleck (fun i => (T i).venue) j} {a} :
    Terrain.Fits A.face v → D.Morn U T v z A φ a →
    ∃ hc : (Terrain.cap o T v z A).Valid U, (Terrain.lease o T v z A φ).Settled hc a
  issue {I : Type} {U : UFrame I} {d : Deck U} {y} {T : I → Terrain l y}
    {j} {φ : Fleck (fun i => (T i).venue) j} {a}
    {f g : Face} {e : I → ℝ} {m} :
    (∀ᶠ i in U.f, 1 ≤ e i) →
    Terrain.Season U f T → Terrain.Season.In f T d.epoch →
    d.Under f → d.Covers g → (P.film.patch T).OK d m →
    g ⊆ f → Morning D U T g φ a →
    ∃ t : XP.Narrow (P.film.years e), Streak tag d T g φ a m t

end OAI.NumberTheory.Langlands.LatticeModifications.KH
