module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Ceremony

/-!
# Local geometry problem for a pair of antennas

We parametrize a gallery of requests by microscope. Functions of microscope,
including geometry of grids and clocks, may depend on both limiting
configurations; **not** on the actual year (including drift and center).
Only the pricing tests themselves can depend on the latter.

All requests need guard estimates for both antennas. We need prices for
one antenna, in the form of a revenue estimate for any joint camera.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply _root_.Filter _root_.Topology

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]

structure Antenna (S : FieldSetup F) (B : Backdrop) (b : Col) (f : Face) (t : Tuner) where
  I : Type
  o : Beacon B I
  l : S.Scope o.p
  s : Study l I
  hub : b ∈ s.f
  sub : s.f ⊆ f
  tuned : o.tuner = t
  leg (i) : S.clock.speed (s.t.colors b) (.inl i) = s.blot.w (.inl i)
  drift : I → Offset S.n F
  still : Tendsto drift s.U.f (𝓝 1)

/-- Through all microscopes at one dress. -/
abbrev Show (S : FieldSetup F) (f : Face) (D : Dress) :=
  ∀ m : Micro, Gallery S f (D.take.stock Badge.chip m)

variable {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress}

namespace Show

def Fits (B : Backdrop) (t : Tuner) (G : Show S f D) (z : ℝ) : Prop :=
  ∀ᶠ m in comap Micro.M atTop, ∀ r ∈ G m, r.Fits B t z

def Thin (G : Show S f D) : Prop :=
  Tendsto (fun m => (G m).card * Rates.super m) (comap Micro.M atTop) (𝓝 0)

end Show

namespace Antenna

variable (a a' : Antenna S B b f t)

lemma slot : b.1 = a.s.j := by
  have : b.1 ∈ a.s.f.slots := Finset.mem_image_of_mem _ a.hub
  simpa [a.s.slots] using this

lemma has : a.s.j ∈ f.slots := a.slot ▸ Finset.mem_image_of_mem _ (a.sub a.hub)

abbrev Center (i) := (a.s.T i).Center f

def On (i) (c : a.Center i) :=
  a.s.blotter.AtBeat i (a.drift i) (c ⟨a.s.j,a.has⟩)

def span (i : S.clock.Panel) :=
  a.s.blot.w i / S.clock.speed (a.s.t.colors b) i

structure Matched : Prop where
  span : a.span = a'.span
  mask : a.s.blot.mask = a'.s.blot.mask
  yaw : a.s.u = a'.s.u
  face : a.s.f = a'.s.f

open scoped Ac

variable [VelocityKit.{0}]

def Guards (G : Show S f D) :=
  ∀ lo > (0:ℝ), ∀ᶠ i in a.s.U.f, ∀ c : a.Center i, a.On i c →
    ∀ d ≥ lo, ∀ x ∈ (a.s.lease a.o D).area i d,
    ∀ r ∈ G (a.s.m D i), ∀ e, r.Acts (o := a.o.out i) t c e →
      rk (Optic.image e (a.s.u*d) (a.s.music D i x)) ≤ (a.s.stock D i).toll d

def Watches (G : Show S f D) (P : a.s.Party a.o D) :=
  ∀ᶠ i in a.s.U.f, ∃ c : a.Center i, a.On i c ∧
    (G (a.s.m D i)).Shows t c (P.band i)

variable [Serre.Available.{0}]

structure Good (G : Show S f D) (z : ℝ) : Prop where
  fits : Show.Fits B t G z
  thin : G.Thin
  left : a.Guards G
  right : a'.Guards G

def Stars (D : Dress) (z η : ℝ) : Prop :=
  ∃ G : Show S f D, Good a a' G z ∧
    ∀ P : a.s.Party a.o D, a.Watches G P → P.Revenue η

def Profit : Prop :=
  ∀ (z : ℝ), ∀ η > (0:ℝ),
    ∃ᶠ W : ℚ in atTop, ∃ n, 2 ≤ n ∧
      ∀ (D : Dress), D.W = W → D.n = n → a.s.Wears D → a'.s.Wears D →
        Stars a a' D z η

end Antenna

def Traffic [VelocityKit.{0}] [Serre.Available.{0}]
    (good : ∀ {I} (o : Beacon B I), S.Scope o.p → Prop) : Prop :=
  ∀ {b f t} {a a' : Antenna S B b f t},
    good a.o a.l → good a'.o a'.l → Antenna.Matched a a' → Antenna.Profit a a'

end OAI.NumberTheory.Langlands.LatticeModifications.Point
