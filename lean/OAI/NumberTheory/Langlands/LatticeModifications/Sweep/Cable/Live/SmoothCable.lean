module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-!
# Smooth slot motion from cable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]
  {d : ℕ} {m : Meter}
  {X Y : Berth} {s : Sonar d Y.dial}
  {S : X.slot.Act ⥤ Y.slot.Act}
  {C : Cable d X.dial Y.dial}
  {P : Y.dial.C ⟶ Y.dial.C} {R : Stand Y.dial} {L : ℝ}

lemma Cable.Live.drift
    (live : C.Live s m)
    (x : X.TruePrice) (y : Y.TruePrice)
    (seat : C.Seat S P R L)
    {z : ℍ} {δ : ℝ} (sm : m.Small z C.a 0 δ)
    (v) :
    Drift (X.slot.P z) (Y.slot.P z) 1 δ v (S.obj v) := by
  apply Drift.pull (x z) (y z)
  have h := live.motion.dress seat.shows
    (f' := fun u => P.obj (C.shuttle u)) (fun _ => ⟨Iso.refl _⟩)
  exact (h z δ sm _).iso (Iso.refl _) (seat.obj v).some.symm

lemma Cable.Live.smooth
    (live : C.Live s m)
    (x : X.TruePrice) (y : Y.TruePrice)
    (seat : C.Seat S P R L)
    {δ : ℝ} (sm : m.Small I C.a 0 δ) (G : Grid) :
    Smooth G S δ := by
  intro n v
  apply live.drift x y seat
  refine ⟨sm.pos, sm.le, ?_⟩
  cases n <;> exact sm.scale

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
