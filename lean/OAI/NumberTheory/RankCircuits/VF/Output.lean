/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Lane
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets
public import OAI.NumberTheory.RankCircuits.Flags.Flag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


/-- Candidate VF output for a fixed archive.
Slot flags and section flags; also legal families of outputs.
Use together with `Dawn` for a coherent array. -/
structure Output (z : Archive) where
  Y (s : Slot) : (z.main.X s).Flag
  K (x : ℝˢ) : (z.main.V x).Flag
  legalY : Legal Y := by legal
  legalK : Legal K := by legal

namespace Output

abbrev fiber (α : Type*) {S : Space} [Law α S] := S

variable {z : Archive}

abbrev space (z : Archive) :=
  fiber ((∀ s, (z.main.X s).Flag) × (∀ x, (z.main.V x).Flag))

instance : Law (Output z) (space z) :=
  Law.pull fun a => (a.Y,a.K)

instance : AllLegal (Output z) :=
  ⟨fun a I => ⟨a.legalY I,a.legalK I⟩⟩

@[legal] theorem legal_mk : Legal (@mk z) := by
  legal_intro I y hy k hk p hp q hq
  exact ⟨hy,hk⟩

@[legal] theorem legal_Y : Legal (@Y z) := by
  legal_intro I o ho
  exact ho.1

@[legal] theorem legal_K : Legal (@K z) := by
  legal_intro I o ho
  exact ho.2

instance : Zero (Output z) := ⟨{ Y := fun _ => 0, K := fun _ => 0 }⟩

@[simp] theorem Y_zero (s) : (0 : Output z).Y s = 0 := rfl
@[simp] theorem K_zero (x) : (0 : Output z).K x = 0 := rfl

instance : Inhabited (Output z) := ⟨0⟩

end Output
end OAI.NumberTheory.RankCircuits.VF
