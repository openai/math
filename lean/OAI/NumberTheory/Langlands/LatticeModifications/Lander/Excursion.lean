module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost

/-!
# Furnace excursions

This interface decouples era age licenses from the mission that supplies
the heat. At a resolved deck epoch it asks for one *flat* tour to actual
pilots. The square that tracks cuts need not literally be a costume tour;
we allow a depot and press and observing kernels with negligible error.
Other prerequisites include agenda checks there, climatic eligibility and
slotwise asymptotically compatible rates.

For thermostatic uniformity we require the missions to be available near
one fitted terrain (they needn't use a compact belt; in particular one can
skip probing bad epochs of noncompact families).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Filter Costume Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

open scoped Topology

variable {T : Theme I} {P : Plate l E s} {x : Yearly E T} {v : ∀ i, (x i).View}

structure Cruise (P : Plate l E s) (x : Yearly E T) (v : ∀ i, (x i).View)
    (m : T.Records) (y : ℕ → S.QuakeShape) where
  J : I → Type
  W : ∀ i, UFrame (J i)
  target : (Σ i, J i) → Terrain l y
  width : (Σ i, J i) → ℝ
  plan : (Σ i, J i) → s.Plan
  scale : (Σ i, J i) → Scale
  view (i : I) (A : Badges) (j : J i) :
    (P.win.locker (width ⟨i,j⟩)).c.Cut (P.actor.wire ((E.mill (m.tray i)).b.v A))

namespace Cruise
variable {m : T.Records}
variable (c : Cruise P x v m y)

abbrev flat (U : UFrame I) := U.bind c.W

abbrev targetSched (w : Σ i, c.J i) := (c.target w).sched

abbrev record (w : Σ i, c.J i) : s.Record :=
  ⟨m.tray w.1, c.plan w, c.scale w⟩

abbrev patch := P.film.patch c.target

def distErr (A : Badges) (w : Σ i, c.J i) : ℝ :=
  dist (c.view w.1 A w.2)
    ((P.win.locker (c.width w)).c.comap ((P.actor.chart (c.record w)).π A) ⊥)

def Docked (i : I) : Prop :=
  ∃ (D : Mirror.Depot ((x i).socket (v i)).palet) (_ : D.Ready)
    (M : Mirror.Press D (x i).wire (c.W i)
      (fun j => (P.win.locker (c.width ⟨i,j⟩)).gear)
      (fun _ => P.actor.wire)),
    ∀ A, A ⊆ (m.tray i).badges →
      M.View _ (((x i).socket (v i)).palet.comap (((x i).chart (m i)).π A) ⊥)
        (c.view i A)

structure Excursion (q : Fuel) (U : UFrame I) (mask : Badges) (f h : Face)
    (r : I → Schedule S.clock) (B : ℝ) (t : Terrain l y) : Prop where
  wide : ∀ᶠ w in (c.flat U).f, 1 ≤ c.width w
  sound : ∀ᶠ w in (c.flat U).f, (c.record w).Sound
  climate : Terrain.Climate (c.flat U) f c.target t
  fits : Terrain.Fits f t
  target : ∀ᶠ w in (c.flat U).f, Terrain.Fits f (c.target w)
  checks : Agenda.Checks c.patch.agenda (c.flat U)
    (fun w => (m.tray w.1).sigils) c.plan
  rate : ∃ lam, Schedule.Quotients r (U.bindFst c.W) c.targetSched h lam ∧
    ∀ a ∈ h.slots, lam a ∈ Set.Icc B⁻¹ B
  docked : ∀ᶠ i in U.f, c.Docked i
  small (A : Badges) : A ⊆ mask → A.Nonempty →
    Tendsto (fun w => c.distErr A w / c.width w /
      (q.rates (c.targetSched w) (m.tray w.1)).unit A) (c.flat U).f (𝓝 0)

end Cruise

/-- Supply of excursions at most epochs, available arbitrarily close
(in the fitted-climate sense) to a common eligible target. -/
def Refuels (P : Plate l E s) (q : Fuel) (x : Yearly E T)
    (v : ∀ i, (x i).View) (d : Deck U) (m : T.Records)
    (h : Face) (r : I → Schedule S.clock) : Prop :=
  ∃ B > (0 : ℝ), ∃ (f : Face) (y : ℕ → S.QuakeShape) (t : Terrain l y),
    h ⊆ f ∧ Terrain.Fits f t ∧
    ∀ D, Terrain.NearFit f t D → ∀ᶠ i in U.f,
      ∃ t' ∈ D, ∃ c : Cruise P x v m y,
        c.Excursion q (d.epoch.inn i) (d.tray i).badges f h r B t'

structure Plate.Ignitor (P : Plate l E s) (q : Fuel) : Prop where
  ignites {I : Type} {T : Theme I} {U : UFrame I} {x : Yearly E T}
      {v : ∀ i, (x i).View} {A : T.Patch} {d : Deck U} {m : T.Records}
      {h g : Face} {r : I → Schedule S.clock} :
    (∀ i, (x i).Ready) → d.Under h → A.Fueled U q r → A.OK d m →
    Refuels P q x v d m h r → g.Nonempty → d.Covers g →
    (x.years v).Age U (x.buttons v) (fun _ => q.d) d g m

/-- All the bare-license outputs for a plate. -/
structure Plate.House (P : Plate l E s) (q : Fuel) : Prop extends P.Warm q, P.Ignitor q

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
