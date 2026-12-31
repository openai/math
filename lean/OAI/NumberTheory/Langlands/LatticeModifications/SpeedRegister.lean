module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rows
public import OAI.NumberTheory.Langlands.RateAtlas
public import OAI.NumberTheory.Langlands.Lab.Pack
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Box

/-!
# Immutable physical registers

None of these labels depend on the clocks (colors, turns), on any
geometric placement or donor, or on the evaluation site.
For a row, take an ordinary **finite** binary message label and a
collection of thermal spare labels, as in `shell:spares`, `rates:coarse`.
The pair in the finite kit (`Micro.equip`) is taken at the
specified rate, giving a label in the ambient kit.
Each leaf has an anchor bit (at target displayed rate 1), plus
all its rows.

We keep thermal spares on *every* row (even where unnecessary),
and budget the spare bits directly in the binary message (so its
label is big enough re-permutation can extract narrower samples).
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression

namespace Micro

variable (m : Micro)

/-- Bit budget. -/
def bits : ℕ := ⌈m.lg ^ 200⌉₊

/-- Binary sample space. -/
abbrev sampleLab := Lab.ofFinite (Fin (2 ^ m.bits))

/-- Sign × sample. -/
abbrev msgLab := (Lab.ofFinite Bool).prod m.sampleLab

/-- Thermal spare index (log₂ bins and depth). -/
abbrev Spare := Fin m.trunc × Fin m.trunc

/-- Cell for thermal spares. -/
def cell (s : m.Spare) : Cell := ⟨2 ^ s.1.val, 2 ^ s.2.val⟩

variable (ι : Type)

/-- Isotropic spare thermal box. -/
def box (s : m.Spare) : Box ι := fun _ => m.cell s

variable [Finite ι]

/-- Spare label. -/
abbrev spareLab : Lab finiteKit := Lab.fpi fun s => (m.box ι s).noise.lab

/-- Finite row label, before replication. -/
abbrev equip := m.msgLab.prod (m.spareLab ι)

/-- Physical rate for the independent Gaussian. -/
def anchorRate : PosReal := ⟨m.rate 1, by positivity⟩

/-- Label carrying the independent Gaussian. -/
def anchorLab {K : LabelKit} (R : RateAtlas K) : Lab K :=
  R m.anchorRate (Lab.ofFinite Bool)

end Micro

namespace Chassis

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable (h : Chassis c) {K : LabelKit} (R : RateAtlas K) (x : Chip) (m : Micro)

/-- Physical register for one row. -/
def rowLab (l) (r : h.Row m l) : Lab K :=
  R (h.rate x m l r) (m.equip (h.Axis m l r))

/-- Physical register for a leaf. -/
def leafLab (l : m.Leaf) : Lab K :=
  (m.anchorLab R).prod (Lab.pack (h.rowLab R x m l))

/-- Physical register for a chip. -/
def chipLab : Lab K :=
  Lab.pack (h.leafLab R x m)

/-- Leaf coordinates on the chip register. -/
def leaves : Lab.Parts (h.chipLab R x m) (h.leafLab R x m) :=
  Lab.Parts.pack _

end Chassis

end OAI.NumberTheory.Langlands.LatticeModifications
