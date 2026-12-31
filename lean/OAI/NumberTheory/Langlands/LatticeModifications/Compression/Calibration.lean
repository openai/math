module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Thermal
public import Mathlib.Analysis.Real.Sqrt

/-!
# Calibration constants

Dependence on repetition rate and geometry is kept explicit. Unlike
`compress`, `cost`, `red`, the calibrations are **normalized per unit
rate**.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Filter

namespace Calibration

abbrev M : Lab finiteKit := Lab.ofFinite Bool

def smooth (s : Scale) : Smooth Unit M := ⟨(), s, id⟩

def cells (k : ℕ) (u : Option Scale) : Cell where
  bins := ⟨k+1, Nat.succ_pos _⟩
  depth := ⟨k+1, Nat.succ_pos _⟩ * match u with
    | none => 1
    | some s => s.d * s.q

def boxes (k : ℕ) (u : Option Scale) : Box Unit := fun _ => cells k u

end Calibration

open Calibration in
/-- Per-axis length correction (independent of smoothing). -/
def cLen (H : Geo finiteKit) (w : ℝ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    lon ((cells k none).thermal H 1) / w - Real.log (k+1)

open Calibration in
/-- Per-axis squared-speed correction. -/
def c2 (H : Geo finiteKit) (w : ℝ) (u : Option Scale) : ℝ :=
  limUnder atTop fun k : ℕ =>
    dist ((boxes k u).state H (u.map smooth) 1) 0 ^ 2 / w - Real.log (k+1)

open Calibration in
/-- Calibrated smooth speed, per unit rate (distance divided by
the step). -/
def speed (H : Geo finiteKit) (w : ℝ) (s : Scale) : ℝ :=
  limUnder atTop fun k : ℕ =>
    let b := boxes k s
    let x := b.state H (smooth s) 1
    dist x (push (b.shift (smooth s) 1) x) / Real.sqrt w / s.η

variable {ι B : Type} {M : Lab finiteKit}

open Classical in
/-- Ordinary/smooth choice on each axis. -/
def Msg.scale (m : Msg ι B M) (i : ι) : Option Scale :=
  m.smooth.bind (fun s => if i = s.axis then some s.scale else none)

def correction [Fintype ι] (H : Geo finiteKit) (w : ℝ) (m : Msg ι B M) : ℝ :=
  ∑ i, c2 H w (m.scale i)

/-- Volume term including length correction. -/
def backLen [Fintype ι] [AddCommGroup B] (H : Geo finiteKit) (w : ℝ)
    (m : Msg ι B M) (J : ML ι B) : ℝ :=
  volumeTerm m J + Fintype.card ι * cLen H w

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
