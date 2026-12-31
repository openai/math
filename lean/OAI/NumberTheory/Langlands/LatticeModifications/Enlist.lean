module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease

/-!
# Enlisting a wage model with statute and warrants

The patch semantic condition. A legend, at its indicated location, operates
an actual bunker payment system; fees visible in the wage model are read out
as raw statutory fees. At high stages, a common statute applies simultaneously
to all the acceptable words.

We formulate this purely as a property at climates (the limit and its
neighborhoods on the ultrafilter). Each fee comparison holds exactly on a large
set uniformly in the pose; the set may depend on fee and on stage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Wall AG Campaign

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} [Serre.Available.{0}]

namespace Ride

variable {H : Fleet R p} {fit : l.Quake → Prop}
  (d : Ride H fit) {Z : Finset ℕ} {σ : Type}
  {J : Type} [Fintype J] [DecidableEq J] {Q : Wall.Shape (l.roster J)}
  {B : Bunker Q}

structure Lodge (Z : Finset ℕ) (σ : Type) (B : Bunker Q) where
  estate : B.Estate σ
  ledger : B.Ledger
  mix : S.Tints Z →ₗ[ℝ] (σ → ℝ)
  loc {v : Venue l d.y} {Z'} : v.Pose Z' → B.Site

namespace Lodge
variable {d} (r : d.Lodge Z σ B)

abbrev L : Legend l d.y Z σ :=
  ⟨r.estate.orchard r.ledger, r.mix, r.loc⟩

structure Stage (i : B.I) where
  scene : Wall.Scene Q l.field
  w : Watcher d.r.v Q
  sees : w.view.Sees d.r.v0 scene
  views : w.view.Views Z
  law : Statute (B.M i) scene
  crop : law.crop = r.ledger.crop i
  depth : law.depth = B.depth i
  fees (a) : ∀ᶠ j in d.U.f, ∀ x, B.fee i a (r.loc x) = law.raw w views a j x
  warrant {A} (ok : d.ok Z A) (hv : d.box.valid A) :
    law.Warrant d.r A d.v (d.box.surface A hv) w (ok.slots.symm ▸ views)
      (r.estate.L i (r.L.width d.t A))

structure Ready : Prop where
  sound : r.estate.Sound
  paid : r.ledger.Paid
  high : ∀ᶠ i in B.skyfilter, Nonempty (r.Stage i)

end Lodge

inductive Enlisted : Legend l d.y Z σ → Prop
  | of {J : Type} [Fintype J] [DecidableEq J] {Q : Wall.Shape (l.roster J)}
      {B : Bunker Q} {r : d.Lodge Z σ B} :
      r.Ready → Enlisted r.L

end Ride

def Fleet.Rider (H : Fleet R p) (fit : l.Quake → Prop) (P : Legend.Patch l) : Prop :=
  ∀ (d : Ride H fit) {Z σ} (L : Legend l d.y Z σ), P.OpenAt L d.t.venue →
    (∃ A, d.ok Z A) → d.Enlisted L

end OAI.NumberTheory.Langlands.LatticeModifications
