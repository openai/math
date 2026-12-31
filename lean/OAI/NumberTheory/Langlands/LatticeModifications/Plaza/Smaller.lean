module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Vase
public import OAI.NumberTheory.Langlands.LatticeModifications.Entry

/-!
# Deployment at earlier shapes

Given an already-ticketed station (e.g., from Feast),
use the Vase guarantee to get tickets also on any smaller pair
of width palettes as in `Slam.Drop`, while retaining the same
appointment and recipe. The stations are exactly the smaller stations
`H.bud`. This method in particular allows further shrinking,
and agrees exactly with shrinking in one go.

At a smaller such station one may wish to change the appointment,
even to one using only these palettes. We also record how to get
a new ranked pad at the same Tempo. See Shape deployment for usage, including restoring tickets
after such a change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray Dais Single

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

namespace Smaller

variable (q : Topic W) (d : Slam.Drop q.s)

abbrev topic : Topic W := { q with ribbon := d }

structure Inside : Prop where
  y : d.G ⊆ q.ribbon.G
  x : d.F ⊆ q.ribbon.F

variable {q d}

lemma Inside.rose (h : Inside q d) : Rose q.θ d.G d.F :=
  ⟨h.y, h.x, d.pinG, d.pinF⟩

lemma window (d : Slam.Drop q.s) {D : Daylight S} {r : Reservoir}
    {s : Salon q.g} {a : ℚ} :
    (topic q d).Window D r s a ↔ q.Window D r s a := by
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, c⟩

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {D : Daylight S} {r : Reservoir} {C : Worth.Patch S}
  {I : Type} {U : UFrame I} {i : q.Pad U} {R : q.Recipe i}

omit [VelocityKit] in
lemma Inside.bud (h : Inside q d) (s : Salon q.g) (a : ℚ)
    (i : q.Pad U) (R : q.Recipe i) :
    (topic q d).station s a i R = (q.station s a i R).bud h.rose := rfl

/-- Ticket inherited at smaller palettes. -/
theorem Inside.ticket [DG.Db.Law] (h : Inside q d) (vase : Vase W r D)
    (t : q.Ticketed D r C i R) : (topic q d).Ticketed D r C i R where
  license :=
    ⟨t.license.safe, fun _ hx => t.license.fits (h.rose.sub hx),
     t.license.viable, t.license.attain⟩
  serves w :=
    (vase.incidence (t.serves ((window d).mp w))).serves h.rose
      (d.lit q.e t.license.safe)

/-- At a ticketed station get the palette bound and a ranked pad
at the same tempo, any name, and any intermediate palette. -/
theorem repadding (t : q.Ticketed D r C i R)
    {s : Salon q.g} {a : ℚ} (w : q.Window D r s a) :
    q.Facet ⊆ i.pal ∧
    ∀ (n : ℕ) (G : Face), q.Facet ⊆ G → G ⊆ i.pal →
      ∃ m, q.Rank ⟨G, i.tempo, n, m⟩ := by
  have apt : q.Apt i := (t.serves w).apt
  obtain ⟨lo, hi⟩ : q.Facet ⊆ i.pal ∧ i.pal ⊆ q.P.face := apt.pal
  exact ⟨lo, fun n _ x y => q.has_rank t.license.viable
    (apt.valid.tempo i.card (Finset.mem_singleton_self _))
    n x (y.trans hi)⟩

end Smaller
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
