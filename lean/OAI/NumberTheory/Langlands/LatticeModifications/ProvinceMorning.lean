module

public import OAI.NumberTheory.Langlands.LatticeModifications.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet

/-!
# Morning

Conditions on an actual microscopic epoch before geography, instance of
saturation/capture and the Stamp laws. Does not include power-sleeve
readiness, wall resolution, or uniform crossing episode lower window
condition for steam.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Mirror Supply Filter

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev Fleet.ore (H : Fleet R p) (S : FieldSetup F) : Fuel :=
  ⟨S.clock.totalDim, H.gears S.chassis⟩

namespace Spark

open CategoryTheory.Langlands

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
  (U : UFrame I)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable (H : Fleet R p) (f : Face) (T : I → Terrain l y) (t : Terrain l y) (mask : Badges)

structure Morning : Prop where
  climate : Terrain.Climate U f T t
  valid : Terrain.On U f mask z
  member : ∀ i, H.has (D i)
  width : ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in U.f, d ≤ (g i).c.W
  good : ∀ᶠ i in U.f, (k i).Good (H.ore S) mask
  paid (A) : A ⊆ mask → A.Nonempty → Paid k U T t (H.ore S) A

variable {k U H f T t mask}

namespace Morning

variable (m : Morning k U H f T t mask)
include m

lemma ci (e : mask.Nonempty) : U.CI :=
  (m.valid.flight.big _ e.choose_spec).ci

lemma station : (Terrain.land T t z).Valid U mask :=
  m.climate.valid m.valid

lemma mono {a : Badges} (e : a ⊆ mask) : Morning k U H f T t a where
  climate := m.climate
  valid := m.valid.sub e
  member := m.member
  width := m.width
  good := m.good.mono fun _ h => h.mono e
  paid A x := m.paid A (Finset.Subset.trans x e)

lemma smaller {f' : Face} (e : f' ⊆ f) (fit : mask.face ⊆ f') :
    Morning k U H f' T t mask where
  climate := m.climate.mono e
  valid := ⟨fit,m.valid.flight⟩
  member := m.member
  width := m.width
  good := m.good
  paid := m.paid

end Morning

end Spark

end OAI.NumberTheory.Langlands.LatticeModifications
