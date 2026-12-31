module
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Vernal
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Zenith
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stay

/-!
# Echo receipts

Criteria for saturation even on a loose word (width tends to x,
not necessarily from above). A medal records that the year tests
are in order for that width, allowing for slack.

Part of the horizontal width argument (Paper 4).
API in `Encore`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} {g : Rise l Unit}

/-- Test on all words for convenience. A single yearly badge glyph is
used at any given test; scores elsewhere are irrelevant there.
Sections side-step dependent rewriting between the glyph and currency words. -/
abbrev EchoScore (S : FieldSetup F) (I : Type) (W : WireSys B.N) :=
  I → ∀ w, B.Cuts S W w

namespace Theatre

/-- Authority for an ordinary year assay (even loose, not necessarily strict Tier),
at a white width x for unary slot. Actual station and deck. -/
structure Medal (x : Qty) (A : I → Tokens) (n : I → Marker) : Prop where
  setup : T.SetUp
  allowed : Allowed U T.d.kit T.f A
  plain : ∀ᶠ i in U.f, (A i).Plain
  white : ∀ᶠ i in U.f, T.f.White (A i).width
  trend : Tendsto (fun i => (A i).width) U.f (𝓝 x)
  paytrend : Tendsto (fun i => (A i).pay.width) U.f (𝓝 x)
  receipts : ∀ᶠ i in U.f, KH.Receipt T.d T.f (A i).width A i
  slots : ∀ᶠ i in U.f, (A i).pay.slots = T.f.slots
  word : ∀ᶠ i in U.f, wordAt (T.r i) (A i) = glyph T.d A i
  unit : ∀ᶠ i in U.f, T.sta.unit n i =
      (B.fuel S).ribbon (glyph T.d A i) * T.t.unit B.gears (glyph T.d A i)
  year {q q' z} : XP.Live T.f q x z → 0 < q → q < q' →
    OpenYear T.d T.f q' z (glyph T.d A)
  tickets {q q' z} : XP.Live T.f q x z → 0 < q → q < q' →
    ∀ᶠ i in U.f,
      Filigree.Ticket (T.d.epoch.inn i) T.f q' z (glyph T.d A) (A i).pay (enlarger T.d)

abbrev Scores (_ : Theatre h U y) := EchoScore S I m.outpost.sys
abbrev atGlyph (A : I → Tokens) (K : EchoScore S I W) := fun i => K i (glyph T.d A i)
abbrev plan : T.Scores := fun i => (T.r i).plan
abbrev FitsScore (A : I → Tokens) (K : T.Scores) :=
  AtOrBelow (o := m.outpost) T.d T.t _ (T.atGlyph A K) (T.atGlyph A T.plan)

variable (a : District g) (z : ℚ) (A : I → Tokens)

/-- Saturated: upper bound of point stamps, least such bound, both
in the order up to negligible normalized gap. -/
abbrev Sated (K : T.Scores) :=
  StampSat (o := m.outpost) T.d T.t T.j a z _ (T.atGlyph A K)

abbrev Waxy (r : Sprig g) (K : T.Scores) :=
  WaxYears (o := m.outpost) T.d T.venue (r.fleck _ T.j) z (T.atGlyph A K)

/-- Criterion of saturation for loose ordinary assays, including horizontal
generation and the balance estimate. Engagement (actual achievement
witness) is issued separately, independent of the choice K. -/
structure EchoEarned (K : T.Scores) : Prop where
  sated : T.Sated a z A K
  balanced : a.Balanced (o := m.outpost) U T.venue z (T.atGlyph A K)
  fits : T.FitsScore A K
  supply (r : Sprig g) : Well (o := m.outpost) a r → ∃ u, T.Waxy z A r u
  hasMint : ∃ M, ∃ p : Coffer g M, a.Cut p
  lit {M} (p : Coffer g M) : a.Cut p → ∀ j, Well (o := m.outpost) a (p.mint j)
  dense {M} (p : Coffer g M) : a.Cut p →
    ∀ u : M × Lift → T.Scores, (∀ j, T.Waxy z A (p.mint j) (u j)) →
    ∀ ε : ℝ, 0 < ε → ∃ R : Finset (M × Lift), ∀ᶠ i in U.f,
      gap (K i (glyph T.d A i)) (R.sup fun j => u j i _) ≤
      ε * T.t.unit B.gears (glyph T.d A i)

end Theatre
end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
