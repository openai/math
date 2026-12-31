module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.GateStock.StockGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable

/-!
# Mast kinematic guarantees for a single task
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

/-- Bulletin issued before apertures are chosen: at a previous label
`s`, Latch requested with fee `η` and aperture tolerance `ε`.
All requests in the bulletin will be honored if the aperture,
static displacement, and erosion are within tolerance. -/
structure Bulletin where
  asks : (s : ℚ) → (z : ℍ) → (b k η ε : ℝ) → Prop

def Bulletin.Ample (B : Bulletin) : Prop :=
  ∀ s z b, ∃ k ≥ 1, ∀ η : ℝ, 0 < η → ∃ ε > 0, B.asks s z b k η ε

/-- Mind the normalization of the mask erosion `ξ` against Bulletin
tolerances (paying also for static displacement, separately). -/
def Bulletin.Quote {X : Dial} (B : Bulletin) (home : ℚ → Set X.C.Obj)
    {F G : X.C.Obj ⥤ X.C.Obj} (α : F ⟶ G) (a c ξ r : ℝ) : Prop :=
  ∀ s z b k η ε, B.asks s z b k η ε → a ≤ ε → |c| ≤ ε → ξ ≤ ε →
    (GateStock.task (home s) α r).Has z b k η


/-- Public issues: dimension externally, meter and bulletin.
Shared by tasks, not tied to a station. -/
structure Rigging where
  meter : Meter
  bulletin : Bulletin

def Rigging.OK (r : Rigging) : Prop := r.meter.OK ∧ r.bulletin.Ample

variable [PricingAPI] {d : ℕ} {X Y : Dial}

abbrev Cable.offset (c : Cable d X Y) : ℝ := (c.y : ℝ) - c.t

/-- Kinematic checks on a cable, for a station equipped with a
(somewhat caller-specified) range of homes. Gives
`Lag`-type gate strength through `quote`; gives the meter
estimates for S (through `Live.motion`) and T (`steady`).
Erosion `ξ` may also include some aperture cost. -/
structure Cable.Taut (c : Cable d X Y) (s : Sonar d Y)
    (r : Rigging) (home : ℚ → Set X.C.Obj) (ξ : ℝ) : Prop extends
    c.Live s r.meter where
  steady : r.meter.Clutches X X c.U.obj c.a c.offset c.r
  promise : r.bulletin.Quote home c.α c.a c.offset ξ c.r

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
