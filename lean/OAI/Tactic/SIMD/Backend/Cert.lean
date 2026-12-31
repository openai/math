module
public import OAI.Tactic.SIMD.Column

/-!
# Checkpoints

The backend builds a DAG computing naturals with proofs of validity.
During code generation, this dependency graph can be cut using
checkpoints: omit an expensive intermediate computation from a proof,
referencing instead an earlier lemma already proving validity of a
specific value. This helps keep the amount of reduction/memory per
kernel-checker task manageable.
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

structure Cert (P : Nat → Prop) where
  val : Nat
  proof : P val

/-- Export validity with value computed by reduction. -/
theorem Cert.exportValue (P) (c : Cert P) (v : Nat) (check : c.val.beq v = true) :
    P v := by
  rw [← Nat.eq_of_beq_eq_true check]
  exact c.proof

/-- A proof-only node. -/
def Fact (p : Prop) (_ : Nat) : Prop := p
abbrev Ticket (p : Prop) := Cert (Fact p)

/-- Row chunk coordinates. -/
structure Span where
  start : Nat
  len : Nat

def Valid (w : Nat) (f : Col w) (s : Span) (x : Nat) : Prop :=
  ∀ i, i < s.len → lane s.len w x i = f (s.start + i)

/-- A chunk computed for column `f`. -/
abbrev Block (w) (f : Col w) (s) := Cert (Valid w f s)

end OAI.Tactic.SIMD.Backend
