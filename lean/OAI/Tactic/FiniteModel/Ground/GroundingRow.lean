module

public import OAI.Tactic.FiniteModel.Ground.GroundingTests
public import OAI.Tactic.SAT.Tables

/-! SAT interface row accessors, following the Codec layout. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground.Row
open SIMD

variable (rows : Col 129)

def low := Col.extract 129 0 64 rows
def high := Col.extract 129 64 65 rows
def top := Col.extract 65 32 33 (high rows)
def lo := Col.extract 64 0 32 (low rows)
def hi := Col.extract 64 32 32 (low rows)
def start := Col.extract 65 0 32 (high rows)
def len := Col.extract 33 0 32 (top rows)
def goal := Col.extract 33 32 1 (top rows)

def atRow (i : Nat) : SAT.Row :=
  ⟨lo rows i, hi rows i, start rows i, len rows i, (goal rows i)[0]⟩

theorem atRow_eq (i) : atRow rows i = Codec.decode (rows i) := rfl

theorem goal_eq {rows i b}
    (h : goal rows i = BitVec.ofBool b) : (atRow rows i).goal = b := by
  unfold atRow
  rw [h]
  cases b <;> rfl

end OAI.Tactic.FiniteModel.Ground.Row
