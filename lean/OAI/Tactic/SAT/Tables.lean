module
public import OAI.Tactic.SAT.Interface
public import OAI.Tactic.SIMD.Basic
public import OAI.Tactic.SIMD.Column

/-!
# Interface columns for concrete SAT instances

Expected declarations for job namespace J:

* `J.inputRows0`, `J.inputRows1`, etc and `J.inputLits0`, ...:
  Nat definitions of packed chunk words (can have salt, e.g.
  `Nat.shiftRight <literal> 64`).
* `J.input : Clauses := ofColumns nr nl r l`, where r, l
  are columns (possibly named) of the form:

      @Col.cat w m .. ..
      lane n w J.inputRows0

  with tree balanced (split at floor(#chunks/2)), word arguments
  via named definitions as above; dimensions as raw Nat literals
  preferred. width=129 Rows, 32 Lits.
  Use at least one chunk (can be empty).
* Similarly `output`.
* Public and exposed.
-/

@[expose] public section
namespace OAI.Tactic.SAT

open SIMD

instance : Codec Row :=
  Codec.via
    (fun r => ((r.lo, r.hi), r.start, r.len, r.goal))
    (fun t => ⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

def ofColumns (nr nl : Nat) (r : Col (Codec.width Row)) (l : Col 32) : Clauses where
  size := nr
  row i := Codec.decode (Col.get nr r i)
  lit := Col.get nl l

end OAI.Tactic.SAT
