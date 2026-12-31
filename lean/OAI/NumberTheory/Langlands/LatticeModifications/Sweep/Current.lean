module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable

/-!
# Energized cables: propagation certificates for preparations and regular steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI]

/-- A transmission budget at a fixed step, chosen before aperture.

Prerequisites:
* Live cable at step label t; aperture and width small.
* Slot transfer matches the cable with stand (carrying/creation)
  costs bounded by L ≥ 1.
* **Prep**: the arrow of T in slot matches cable (e.g. normalized
  match checked via iso square).
* **Regular**: the attaching arrow of S matches cable; a latch is
  available at input with given accuracy.

Conclusion: transmission certificate, with error multiplying
constant K and work multiplying constant D := K * L.

Separately one derives gliding kinematics (from `Live.motion` and
`Seat` for small apertures); the moving seed condition `Seeded`
is up to the client building the attachment data.
-/
def Current (d : ℕ) (m : Meter) (w : Watch) (t : ℚ) (k K : ℝ) : Prop :=
  ∀ {X Y : Berth} {s : Sonar d Y.dial}
    {S : X.slot.Act ⥤ Y.slot.Act}
    {C : Cable d X.dial Y.dial}
    {P : Y.dial.C ⟶ Y.dial.C}
    {R : Stand Y.dial} {L : ℝ},
    1 ≤ L → C.t = t → C.Live s m → C.Fits w →
    X.TruePrice → Y.Reporting s → C.Seat S P R L →
    (∀ {T U : X.slot.Act ⥤ X.slot.Act} (α : T ⟶ U),
      C.Routed (Y := Y) α →
      Passes S (shortfall α) (Y.tests (w.spot d t) R) K (K*L)) ∧

    (∀ {F : X.slot.Coef ⥤ Y.slot.Act}
      (β : (X.slot.Γ t ⋙ F) ⟶ S),
      C.Loaded P R L β →
      ∀ {R' : Stand X.dial} {z : ℍ} {η : ℝ},
      0 ≤ η → R'.Latches C.α z |(t:ℝ)| C.r k η →
      Carries (X.tests z R') (Y.tests (w.spot d t) R) β C.y K (K*L) η)

class CurrentAPI : Prop where
  supply (d : ℕ) {m : Meter} {w : Watch} (fits : w.Fits m)
    (t : ℚ) (k : ℝ) (hk : 1 ≤ k) :
    ∃ K : ℝ, 2 ≤ K ∧ Current d m w t k K

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
