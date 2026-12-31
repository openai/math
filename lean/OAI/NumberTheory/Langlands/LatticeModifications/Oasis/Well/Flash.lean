module
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Morn

/-!
# Unary sticker geometry at the year epochs

Eligibility for settling and tiling unary Era shots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter Stereo Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {s : Script}

abbrev Well.zoom (x : Well l a U s) (i : I) := (x.d.tray i).badgeZoom

/-- Booking a single Era sticker earns unary eligibility at fixed badge words
for the whole speed-profile fleet, on sufficiently good epochs. -/
def Well.FlashAt (x : Well l a U s) (D : Daylight S) (g : Dial l a) (r : l.RootDay a)
    (j : ℕ) (k : Sticker I) : Prop :=
  ∀ᶠ i in U.f, let V := x.d.epoch.inn i
    ∃ A : Badges, (∀ᶠ n in V.f, A.withZoom (x.zoom n) = k.word x.m.tray n) ∧
    (∀ b ∈ A, b.exp < 1) ∧ Terrain.On V g.pair.face A x.zoom ∧
    (∃ t, Terrain.Climate V g.pair.face x.T t ∧ Terrain.Fits g.pair.face t) ∧
    ∀ t, Terrain.Climate V g.pair.face x.T t → Terrain.Fits g.pair.face t →
      ∀ f : Fleck (fun n => (x.T n).venue) j,
        f.FirstLight V r → f.blot.w = g.w → D.Morn V x.T t x.zoom A f g.j

abbrev Well.Flash (x : Well l a U s) (D : Daylight S) (g : Dial l a) :=
  x.FlashAt D g g.n.ref

def Well.StageLightAt (x : Well l a U s) (D : Daylight S) (g : Dial l a) (r : l.RootDay a) : Prop :=
  ∀ j f, f ⊆ g.pair.face → f.slots = {j} → ∀ k : Sticker I, k.Focal (x.m.station U f) →
    (∃ c ∈ f, g.hi * g.j < k.fare c) → x.FlashAt D g r j k

abbrev Well.StageLight (x : Well l a U s) (D : Daylight S) (g : Dial l a) :=
  x.StageLightAt D g g.n.ref

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
