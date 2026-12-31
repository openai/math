module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Booked
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Warming
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.SlipDraw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Supply AssayRun FieldSetup.Scope

set_option autoImplicit false

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {g : Foundry B S} {s : g.Shop} {l : S.Scope p} {H : Fleet B.rates p}
variable {m : Actual B p} (h : m.Warranty s l H)
variable {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
variable (a : Shooting h.tape U y) (f : Face)

/-- Authenticity F certification at the actual earnings apparatus. -/
structure Salary : Prop where
  calendar : Calendar h a f
  assay : ∀ᶠ i in U.f, ∀ t, a.Weather f i t →
    ∀ (A : Badges), A ⊆ a.mask i → A.Nonempty →
      Slip (o := m.outpost) (projection a i) f a.T t A (fun j => seed (a.back j) A)

/-- At a warming fleet, any booked shooting on an authentic tape. -/
theorem salary (warm : H.Warming (l := l) Quake.InSeason) (auth : h.tape.Auth H)
    (b : a.Booked f) : Salary h a f := by
  refine ⟨dated h a f b,?_⟩
  filter_upwards [booked a auth b] with i session t w A sub ne
  let : StarTensor m.outpost.C := inferInstanceAs (StarTensor m.R.C)
  let : WindowTensor m.outpost.C := inferInstanceAs (WindowTensor m.R.C)
  exact certify h.gears auth.member warm (Matinee.seed a session w.climate w.fits sub ne)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
