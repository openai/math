module

public import OAI.NumberTheory.Langlands.LatticeModifications.Account

/-!
# Raw horizontal bump

Earnings in actual raw rank: moving an *individual* wax appointment along a
plain enlargement. Valid without width convergence. Mesh invoice at yaw +
yaw zero.

`Bump`: ledger law (Prop-API). Inputs: an actual stay (`KH.Stay`), wage
appointment (`Morning`), and wax cut(s) on ticker(s). Outputs:
* rank calibrated (point rent: notably **independent** of width)
* plan occupancy
* enlargement: according to the raw evaluation-side wires, restriction of
  the bigger appointment lives inside the smaller appointment tensored with
  everything. Charged in **output physical rank units** (fusion).
* marker unit identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

structure Ticker (d : Deck U) (g : Face) (A : I → Tokens) : Prop where
  allowed : Allowed U d.kit g A
  plain : ∀ᶠ i in U.f, (A i).Plain
  white : ∀ᶠ i in U.f, g.White (A i).width


variable (v : Stay h.plate U y)

abbrev Stay.Cutting (A : I → Tokens) :=
  ∀ i, m.outpost.Cuts S (v.letters A i)

/-- Evaluation-side widening (no restriction on the extra factor). -/
abbrev widen (o : Outpost B) {a : Sigils} (u t : Sigils) (k : o.Cuts S a) : o.Cuts S t :=
  o.sys.map ((B.lib S).mul a u t) (o.sys.ten.cyl _ k)

variable {j : ℕ}

structure StickerJob (φ : Fleck (fun i => (v.T i).venue) j)
    (a z : ℚ) (A : I → Tokens) (k : v.Cutting A) : Prop extends Ticker v.d v.g A where
  live : ∀ᶠ i in U.f, XP.Live v.g a (A i).width z
  wax : WaxYears v.d v.T φ z k


structure Bumping (D : Daylight S) (v : Stay h.plate U y) : Prop where
  unit {A : I → Tokens} : Ticker v.d v.g A → ∀ n : I → Marker,
    (∀ᶠ i in U.f, (v.d.kit i).Marked (A i) (n i) ∧ (n i).slots = v.g.slots) →
    ∀ᶠ i in U.f, v.sta.unit n i =
      (B.fuel S).ribbon (v.letters A i) * v.billUnit i (v.letters A i)

  wins {j : ℕ} {φ : Fleck (fun i => (v.T i).venue) j} {a z A k} :
    Morning D U v.T v.g φ a → 0 < z → StickerJob v φ a z A k →
      Tendsto (fun i => rk (k i) / v.billUnit i (v.letters A i)) U.f (𝓝 (φ.blot.rent z)) ∧
      Tendsto (fun i => gap (k i) (v.plan i (v.letters A i)) /
        v.billUnit i (v.letters A i)) U.f (𝓝 0)

  fuse {j : ℕ} {φ : Fleck (fun i => (v.T i).venue) j} {a z A C T k j'} :
    Morning D U v.T v.g φ a → 0 < z →
    StickerJob v φ a z A k → Ticker v.d v.g C → StickerJob v φ a z T j' →
    (∀ᶠ i in U.f, CatWords (A i) (C i) (T i)) →
    Tendsto (fun i => gap (j' i) (widen m.outpost (v.letters C i) _ (k i)) /
      v.billUnit i (v.letters T i)) U.f (𝓝 0)


def Bump (D : Daylight S) (h : m.Warranty s l H) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} (v : Stay h.plate U y), Bumping D v

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
-- Compare Load.receipts (fixed lower width).
lemma Ticker.receipts {d : Deck U} {g A} (a : Ticker d g A) (v : d.Valid) :
    ∀ᶠ i in U.f, Receipt d g (A i).width A i := by
  have cash : ∀ᶠ i in U.f, glyph d A i = (A i).pay.withZoom (enlarger d i) := by
    filter_upwards [a.plain] with i p
    rw [← p.base (d.tray i)]
    rfl
  filter_upwards [cash, v.freeze a.allowed.valid, d.epoch.eventually_iff.mp cash,
    a.plain, a.white, a.allowed.valid, a.allowed.fits, v.race]
    with i cash fix paid pl curr aa fit race
  have badges := pl.badges (v.tray_names i) aa
  refine ⟨cash, fix, ?_, pl.lower, ?_,
    ⟨pl.face fit curr.supports, race.flight.mono badges⟩⟩
  · filter_upwards [paid,fix] with j p e
    rw [p, e]
  · intro b hb
    obtain ⟨r, rfl⟩ := (Tray.of_badge (badges hb)).2
    exact r.expo.2.2

end OAI.NumberTheory.Langlands.LatticeModifications.KH
