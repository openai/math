module

/-!
# Bit-vertical SIMD lanes

Semantic accessor for a bit-vertical packed column of data. This is meant for
*specification* and small examples; the proof-critical checker should not
evaluate `lane` on large numbers.
-/

@[expose] public section

namespace OAI.Tactic.SIMD

/-- Interpret a natural as `n` lanes of width `w`, bit-major layout:
bit `k` of lane `i` is at absolute bit index `k*n+i` (little-endian).
No constraint on high bits. -/
def lane (n w x i : Nat) : BitVec w :=
  match w with
  | 0 => 0
  | k+1 => (lane n k x i).cons (x.testBit (k*n+i))

theorem lane_getLsbD {n w x i k : Nat} (hk : k < w) :
    (lane n w x i).getLsbD k = x.testBit (k*n+i) := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [lane, BitVec.getLsbD_cons]
    split
    · subst k; rfl
    · exact ih (by omega)

end OAI.Tactic.SIMD
