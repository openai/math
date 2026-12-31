module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Berth.Report
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Stand.Expand

/-!
# Preparing effective slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- A set of recent births determines a stand, at actual mass cost.
Later we use the saturated stand. -/
def Homes {X : Dial} (s : Set X.C.Obj) : Stand X :=
  fun v m => v ∈ s ∧ m = (X.price I).mass v

/-- Shared settings over an itinerary. -/
structure Schedule where
  G : Grid
  m : Meter
  w : Watch
  /-- Predicted latch cost bound -/
  k : ℕ → ℝ
  /-- Range of steps -/
  size : ℕ

def Schedule.OK (r : Schedule) : Prop :=
  r.m.OK ∧ r.w.Fits r.m ∧ ∀ n, 1 ≤ r.k n

def Schedule.z (r : Schedule) (n : ℕ) : ℍ :=
  r.w.spot r.G.d (r.G.label n)

/-- Effective station with choices of stand. -/
structure Inn extends Berth where
  home : ℚ → Set dial.C.Obj

def Inn.stand (X : Inn) (r : Schedule) (n : ℕ) : Stand X.dial :=
  (Homes (X.home (r.G.label n))).expand

def Inn.port (X : Inn) (r : Schedule) (n : ℕ) : Port X.slot :=
  X.toBerth.port (r.z n) (X.stand r n)

/-- Readiness to use in a dash. When using a particular cable
the sonar reporting must match that cable's choice. -/
def Inn.Open [Probe.PricingAPI] (X : Inn) (r : Schedule) : Prop :=
  X.slot.Q.IsIntegral ∧ ∃ σ : Sonar r.G.d X.dial, X.Reporting σ

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
