module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Box

/-!
# Physical view for grading

Zoom and amplitude conventions on the physical data input to graded transmission.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

/-- Physical arithmetic, viewed in final units via `q`. -/
structure View (A : Base) where
  /-- Emitter spindle (e.g., after tensoring to account for a chosen context). -/
  s : Spindle A.R
  /-- Amplification of age. -/
  q : ℝ
  qpos : 0 < q

namespace View

variable {A : Base} (v : View A)

/-- Scale factor for rank and cost. -/
def c : ℝ := v.q⁻¹

theorem cpos : 0 < v.c := inv_pos.mpr v.qpos

/-- Box as viewed physically. -/
@[instance_reducible] def physical {L : ℝ} (D : Box L) : Box L :=
  ⟨D.band.shift (-Real.log v.q), v.q * D.age, mul_pos v.qpos D.pos⟩

/-- Tape bundle at width `w` (in final units). -/
abbrev T (w : ℝ) : A.R.Bundle := v.s.X (v.q * w)

/-- Underlying generic cuts. -/
abbrev Cut (w : ℝ) := (v.T w).Cut

/-- Window cuts. -/
abbrev Win (w : ℝ) (p : Nat.Primes) (a b : ℝ) : Type :=
  Sb (A.P.reduce p a b (v.T w).obj)

/-- Box cut. -/
@[instance_reducible] def box (w : ℝ) (D : Box 0.54) : v.Cut w :=
  v.s.box (v.q * w) (v.physical D)

/-- Single-prime Hop, `w → u`. -/
@[instance_reducible] def rad (p : Nat.Primes) (u w : ℝ) : Mor (v.T w).obj (v.T u).obj :=
  v.s.rad (v.q * w) (v.q * u) (Finsupp.single p (v.q * w - v.q * u))

abbrev radG (p : Nat.Primes) (u w : ℝ) : Mor (v.T w).gen (v.T u).gen :=
  (v.T w).map (v.T u) (v.rad p u w)

/-- Specialization. -/
abbrev sp (w : ℝ) (p : Nat.Primes) (a b : ℝ) : v.Cut w → v.Win w p a b :=
  A.P.sp p a b (v.T w)

end View

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
