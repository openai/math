module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep

/-!
# Arrangement of panels

Rank-one legs with stable names through recuts. In particular the static layout for
clocks is independent of order and of the species of each leg.

Here there are three actual jumps per leg. This is for reading with the standard and
dual summands (with scalar corrections), a simplification of Paper 4 `tag:reading`.
The two dummy jumps record margins (cf. Paper 5 `face:color`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Data of auxiliary panels and worker hardware knob. -/
structure PanelData where
  m : ℕ
  dim : Fin m → ℕ
  /-- Strict upper bound on log length spread within each auxiliary panel.
  Can be set to the log period at a fixed donor. -/
  auxCap : {x : ℝ // 1 ≤ x} := ⟨1, le_rfl⟩
  /-- A hardware dial for worker perturbations (on all panels). Bounds
  their amplitude on the log-time axis. -/
  knob : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩

/-- A list of modifications with named legs. -/
structure Arrangement (n : ℕ) (E Leg : Type) where
  order : List Leg
  step : Leg → Step n E
  aux : PanelData
  rank_one : ∀ i, (step i).rank = 1
  nodup : order.Nodup
  mem : ∀ i, i ∈ order

/-- Clock layout for rank-one legs. The log spread within each leg is restricted to `<1`. -/
def PanelData.clock (w : PanelData) (n : ℕ) (Leg : Type) : ClockData Leg where
  auxN := w.m
  dim := Sum.elim (fun _ ↦ n - 1) w.dim
  jumps := fun _ ↦ 5
  onsetLeg := fun _ ↦ 1
  band := 1
  jumps_pos _ := Nat.zero_lt_succ _
  band_pos := zero_lt_one
  auxCap := w.auxCap
  knob := w.knob

variable {n : ℕ} {E Leg : Type}

/-- Clock layout. -/
abbrev Arrangement.clock (A : Arrangement n E Leg) : ClockData Leg :=
  A.aux.clock n Leg

/-- List of modifications in order. -/
def Arrangement.word (A : Arrangement n E Leg) : List (Step n E) :=
  A.order.map A.step

end OAI.NumberTheory.Langlands.LatticeModifications
