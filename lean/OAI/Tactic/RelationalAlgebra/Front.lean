module

public import OAI.Tactic.RelationalAlgebra.Front.Command

/-!
# Expressing finite proof rules in Lean

Use `ra_schema` to associate ordinary Lean theorems with rules of a finite
problem. The command generates a proof of each rule in terms of packed bit
vectors. The resulting certificates can then be checked against the original
Lean predicates.

In this example a row is marked when its flag is set. The rule exposes the
value of that flag as a witness.

```lean
module

public import OAI.Tactic.RelationalAlgebra.Front

@[expose] public section
open OAI.Tactic.SIMD

def Marked (flags : Table Bool) (i : BitVec 8) : Prop :=
  flags.row i.toNat = true

theorem marked_row (flags : Table Bool) (i : BitVec 8) (h : Marked flags i) :
    ∃ b, b = flags.row i.toNat ∧ b = true :=
  ⟨_, rfl, h⟩

ra_schema FlagRows where
  param flags : Table Bool
  predicate marked := Marked flags
  rule row := marked_row flags
```

For example, `FlagRows.pred.marked` is the packed predicate and
`FlagRows.rule.row` proves the rule on packed inputs. To apply a checked
refutation to the original `Marked` predicate, use `FlagRows.transfer.marked`.

## Declaring a schema

* Start with the dictionary. A `param` is a scalar of fixed type with a
  `Codec` instance, or a table of such scalars. Use `define` for objects
  constructed from earlier entries.
* Use `scalar` for a function of the dictionary and `obligation` for a
  proposition the concrete dictionary must satisfy.
* Give shared variables and hypotheses with `env`. Generated rules take
  these arguments after the dictionary.
* Associate each predicate name with a Lean predicate. Use `decreases` to
  attach a natural-valued measure to its arguments.
* Supply each `rule` or `forward` by applying a Lean theorem to the
  dictionary and environment.

The command reads binders and connectives syntactically. Write arguments in
predicate order and keep top-level binders visible. Predicate matching uses
the head constant and arity. If two predicates share both, an exact match on
the leading arguments takes precedence over definitional equality.

## Rule bodies

A `forward` rule concludes a single predicate from predicates and scalar
hypotheses. An ordinary `rule` starts from a predicate and may introduce
existential witnesses. Write its conclusions as a conjunction of predicates
and scalar facts. An implication adds a scalar guard to its consequent. To
use a recursive conclusion, put its strict measure decrease immediately
before the predicate in a conjunction, `μQ y < μP x ∧ Q y`.

Scalar expressions use the fragment described in `OAI.Tactic.SIMD.Tactic`.
Read table entries with `.row`. If a rule needs the size of a symbolic table,
pass that size as a separate parameter.

## Representation

Dictionary scalars occupy one bit vector each. A table occupies a size and a
column. Predicate arguments, rule parameters, and witnesses each form a
packed tuple with the first component in the low bits. Guards test for the
one-bit value one. Packed table literals must have zero bits above their
declared size. For external data, use `packed_table%` from `SIMD.PackedTable`.

The problem exporter calls `RelationalAlgebra.Front.getMetadata` on the
schema name. Call `Metadata.export` on the result to obtain the text
representation for a certificate generator.
-/
