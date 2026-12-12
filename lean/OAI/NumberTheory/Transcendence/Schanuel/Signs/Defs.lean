module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Grading
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open MovingFlags Growth Register Metric
open scoped Alphabet

variable {ι α : Type}

def rise {R : Type*} [One R] [Zero R] (z : R) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R :=
  Matrix.fromBlocks 1 (Matrix.of fun _ _ => z) 0 1

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

/-- The graph of an edge, as a function of the slope. -/
def graph (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : Register B n (Unit ⊕ Unit) :=
  push (rise z) (pair x y)

/-- How much of an edge is active for a scalar. -/
def active (x y : Register B n Unit) (z : UltraGerm B.U ℂ) : RealGerm B.U :=
  LimitState.D (push (z • (1 : Matrix Unit Unit (UltraGerm B.U ℂ))) y) x

/-- Positive: the graph takes holomorphic slopes to discs. -/
def Pos (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => f i (z i)))

/-- Negative: the graph takes antiholomorphic slopes to discs. -/
def Minus (x y : Register B n Unit) : Prop :=
  ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
    (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
    Disc (fun z => graph x y (seqGerm B.U fun i => star (f i (z i))))

def cut (M : DigitScale ι) (c : ℝ) (i : ι) : ℕ :=
  min (M.width i) (M.N i + ⌈c * M.r i⌉₊)

/-- Edge resolved: the length of the edge detected after throwing away
the tail of the scalar register beyond a finite number of widths r. -/
def Resolved {M : DigitScale ι} [Finite α] (x y : FullRegister M α) : Prop :=
  ∃ c : ℝ, LimitState.D (lowBits (cut M c) y) (lowBits (cut M c) x) = LimitState.D y x

end OAI.NumberTheory.Transcendence.Schanuel.Signs
