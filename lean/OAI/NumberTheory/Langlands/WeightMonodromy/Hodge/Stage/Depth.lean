module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Tests

/-!
# Experiment depths

Numeric scales shared by rational effectivity and weighted traces.
Other choices with the right strict inequalities would work.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

namespace Stage

variable (s : Stage) (p : ℕ)

/-- Reciprocal of the mass on the terminals. -/
def denom : ℕ := p ^ s.m * s.m ^ 16

/-- Precision request for motion (depths of errors in untilt parameter). -/
def contact : ℕ := s.m ^ 8

/-- Extraction cutoff for terminal use. -/
def terminal : ℕ := p ^ s.m * s.m ^ 32

/-- Extraction cutoff for center use. -/
def center : ℕ := s.m ^ 16

variable [Fact p.Prime]

theorem denom_pos : 0 < s.denom p :=
  Nat.mul_pos (Nat.pow_pos (Fact.out : p.Prime).pos) (Nat.pow_pos s.m_pos)

theorem terminal_pos : 0 < s.terminal p :=
  Nat.mul_pos (Nat.pow_pos (Fact.out : p.Prime).pos) (Nat.pow_pos s.m_pos)

theorem center_pos : 0 < s.center :=
  Nat.pow_pos s.m_pos

end Stage

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
