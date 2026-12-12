module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Readout of the target tensor in the obstruction for chains -/

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine


/-- Input port, output port, station bits (in this order). -/
abbrev Entry (E : Type) (k : ℕ) := E × E × (Fin k → Fin 2)

/-- Input target index, output target index, station-group target index. -/
abbrev Out (R D : Type) := (R × D) × (R × D) × R

open Classical in
def delta (R D : Type) (w : Out R D) : ℂ :=
  if w.1 = w.2.1 ∧ w.1.1 = w.2.2 then 1 else 0

variable {R D E : Type} {k : ℕ} [Fintype E]

/-- Apply three matrices (row index first). -/
def read (A : Entry E k → ℂ)
    (X Y : R × D → E → ℂ) (Z : R → (Fin k → Fin 2) → ℂ)
    (w : Out R D) : ℂ :=
  ∑ i : Entry E k, A i * X w.1 i.1 * Y w.2.1 i.2.1 * Z w.2.2 i.2.2

def frob {I : Type} [Fintype I] (A : I → ℂ) : ℝ := √(∑ i, ‖A i‖ ^ 2)


/-- There is a bounded readout approximating the target
in relative Frobenius error. Bound readout entries in bits. -/
def Readout (r d : ℕ) (A : Entry E k → ℂ) (L ε : ℝ) : Prop :=
  ∃ (X Y : Fin r × Fin d → E → ℂ) (Z : Fin r → (Fin k → Fin 2) → ℂ),
    (∀ i j, ‖X i j‖ ≤ (2 : ℝ) ^ L) ∧
    (∀ i j, ‖Y i j‖ ≤ (2 : ℝ) ^ L) ∧
    (∀ i j, ‖Z i j‖ ≤ (2 : ℝ) ^ L) ∧
    frob (read A X Y Z - delta (Fin r) (Fin d)) ≤ ε * frob (delta (Fin r) (Fin d))

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Engine
