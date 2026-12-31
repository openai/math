module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Original
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Episode
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.OriginalProof

/-! Scheduling. Epoch assay year, through actual earnings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Supply

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {g : Foundry B S} {s : g.Shop} {l : S.Scope p} {H : Fleet B.rates p}
variable {m : Actual B p} (h : m.Warranty s l H)
variable {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable (a : Shooting h.tape U y) (f : Face)

/-- Aligned earning years. -/
structure Calendar : Prop where
  annual : ∀ᶠ i in U.f, Recorded h a i ∧
    ∀ᶠ j in (a.year i).f, a.year j = a.year i ∧ a.mask j = a.mask i ∧ Recorded h a j
  zoom : a.z = fun j => (a.d.tray j).badgeZoom
  race : ∀ᶠ i in U.f, (a.d.tray i).Race (a.year i) a.d.tray
  weather : ∀ᶠ i in U.f, ∃ t, a.Weather f i t
  diagonal (P : UFrame I → Badges → I → Prop) :
    (∀ᶠ i in U.f, ∀ᶠ j in (a.year i).f, P (a.year i) (a.mask i) j) →
    ∀ᶠ i in U.f, P (a.year i) (a.mask i) i

theorem dated (b : a.Booked f) : Calendar h a f where
  annual := record h a b
  zoom := funext fun j => congrArg Tray.badgeZoom (b.back j)
  race := b.under.valid.race
  weather := by
    have seas : ∀ᶠ i in U.f, Terrain.Season (a.year i) f a.T := b.winter
    filter_upwards [seas] with i w
    obtain ⟨t, ft, c⟩ := w.limit
    exact ⟨t, c, ft⟩
  diagonal P hp := by
    apply a.epoch.eventually_iff.mpr
    filter_upwards [record h a b, hp] with i page hi
    filter_upwards [page.2, hi] with j r hj
    rw [r.1, r.2.1]
    exact hj

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
