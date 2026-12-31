module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
# Finite-duration individual test API

For a pose we speak of the *needle*, computed from the generic
rectangle, and the *sample*, intended to literally follow the
arithmetic trajectories through finite durations. Both are local
subobjects in a window Ω on the packet attained at a pose-year.
We use asymmetric `gap` (local length); reduction of generic cuts
is by saturation.

This file just specifies comparison and test predicates. Actual
recipe and its provenance separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open CategoryTheory.Langlands

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- Durations (`d`, in price units) large enough up through width H
(units of evaluation; local length normalized to per-rank = width
when saturated). -/
def Long (w : Sigils) (d : Badge → ℝ) (H : ℝ) : Prop :=
  ∀ b ∈ w.forget, (w.micro b).peak * H ≤ d b

/-- Abstract year kit. Uses the same recipe whenever the
terrain and sigil-word agree. Can run on a pose with excess slots. -/
structure Sampler (D : Vox R p C) (l : S.Scope p) (y : ℕ → S.QuakeShape) where
  sample (t : Terrain l y) (w : Sigils) {Z} (P : t.venue.Pose Z)
    (d : Badge → ℝ) (Ω h : ℝ) : Sb (win Ω (D.parcel S w))

/-- Recession offer in a window Ω starting at the base mark on the packet.
Height h above the base mark. Saturate the generic rectangle. -/
abbrev needle (D : Vox R p C) {l : S.Scope p}
    {y : ℕ → S.QuakeShape} (t : Terrain l y) (w : Sigils) {Z}
    (P : t.venue.Pose Z) (Ω h : ℝ) : Sb (win Ω (D.parcel S w)) :=
  genRed Ω (D.rect t w P) ⊓ Depths.K h _

variable {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Sampler

variable (σ : Sampler D l y)

/-- For one word w at one year: compare sample and needle,
all poses to tier n, up to individual error tolerance ε. -/
def Match (t : Terrain l y) (w : Sigils) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {Z}, w.forget.slots ⊆ Z → ∀ P : t.venue.Pose Z, t.Allows w n P →
    ∀ Ω H h : ℝ, 0 < Ω → 0 < H → h ≤ Ω → h ≤ H → ∀ d, Long w d H →
      gap (σ.sample t w P d Ω h) (needle D t w P Ω h) ≤ ε * w.mass * max h 0 ∧
      gap (needle D t w P Ω h) (σ.sample t w P d Ω h) ≤ ε * w.mass * max h 0

/-- For one generic cut c at a year: it passes the individual
containment tests to tier n and tolerance ε. -/
def Pass (t : Terrain l y) (w : Sigils) (n : ℕ) (ε : ℝ) (c : Sb (gen C (D.parcel S w))) : Prop :=
  ∀ {Z}, w.forget.slots ⊆ Z → ∀ P : t.venue.Pose Z, t.Allows w n P →
    ∀ Ω H h : ℝ, 0 < Ω → 0 < H → h ≤ Ω → h ≤ H → ∀ d, Long w d H →
      gap (σ.sample t w P d Ω h) (genRed Ω c) ≤ ε * w.mass * max h 0

/-- Through any valid station, sample and needle agree in the individual limit. -/
def Valid : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y} {t} {z} {A : Badges},
    (Terrain.land T t z).Valid U A →
      ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ i in U.f, σ.Match (T i) (A.withZoom (z i)) n ε

/-- Through a regime: passing the individual tests on all bounded
tiers with vanishing relative error. -/
def Tests (U : UFrame I) (T : I → Terrain l y) (w : I → Sigils)
    (c : ∀ i, Sb (gen C (D.parcel S (w i)))) : Prop :=
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in U.f, σ.Pass (T i) (w i) n ε (c i)

end Sampler
end OAI.NumberTheory.Langlands.LatticeModifications.OZero
