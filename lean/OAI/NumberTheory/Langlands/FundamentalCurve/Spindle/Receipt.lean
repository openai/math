module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Card

/-!
# Seed receipts

Interface for the calibration and stopping step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle Filter Topology
open scoped Matrix.Norms.Elementwise

abbrev Leaf := State (Test (Fin 2))
def aFee (x : Plane) : Test (Fin 2) := probe 0 x
def bFee (x : Plane) : Test (Fin 2) := probe 1 x

def a0 : Plane := Pi.single 0 1
def a1 : Plane := Pi.single 1 1

/-- Paid ledger entries for a rich and fallback card.
The Euler cost is a discrepancy from the grading.
Sign: B mutual Euler `e_BB` zero here; thus `State.b_BB = -det`.
-/
structure Receipt (κ : ℝ) (s : Leaf) (C D : Card) : Prop where
  back : D.Back
  cross (x y) : C.cross x y = s.g (aFee x) (bFee y)
  det : C.dt = - s.b (bFee a0) (bFee a1)
  e (x y) : C.e x y = s.b (aFee x) (aFee y)
  v0 (x) : 0 ≤ C.v x
  w0 (x) : 0 ≤ C.w x
  v (x) : C.v x ≤ κ^2 * s.r (aFee x) - 2*κ * s.b (aFee x) (aFee x)
  w (x) : C.w x ≤ s.r (bFee x)
  g (x) : C.avg (fun i => (diag (C.g i) x)^2) ≤ s.g (aFee x) (aFee x)
  t (x) : C.avg (fun i => (diag (C.t i) x)^2) ≤ s.g (bFee x) (bFee x)
  dg (x) : D.avg (fun i => (diag (D.g i) x)^2) ≤ s.w (aFee x)

def Paid (B : Bank) (κ : ℝ) : Set Leaf :=
  {s | ∃ X ∈ B, ∃ C ∈ X, ∃ D ∈ X, Receipt κ s C D}

/-- Moments needed at a released state. -/
structure Spark (s : Leaf) (a : ℝ) : Prop where
  cross x y : s.g (aFee x) (bFee y) = a * dotProduct x y ^ 2
  bAA x y : s.b (aFee x) (aFee y) = 0
  bBB : s.b (bFee a0) (bFee a1) = 0
  a x : s.r (aFee x) = 0
  b x : s.r (bFee x) = 0

/-- Compatible receipts starting near release. -/
def Stock (B : Bank) : Prop :=
  ∃ K s, ∃ (a : ℝ), 0 < a ∧ Spark s a ∧ s ∈ closure (Paid B K)

/-- Stopping block obligation. -/
class StopAPI : Prop where
  convex {B : Bank} (h : OpenBank B) (K : ℝ) : Convex ℝ (Paid B K)
  start {B : Bank} (h : OpenBank B) (s : Stock B) : Start B
  result {B : Bank} (h : OpenBank B) (s : Start B) (a : ℝ) (ha : 0 < a) : Result B a

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
