module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeRecut

/-!
# Horizontal movements of a quake

`still` for changes away from old slots,
`cross` for passing from a chamber to a wall on a palette using only the
chamber, `cw` and `ccw` for the two directions of recutting.

All cases are directed. In the crossing case the target may be either a
wall or a single chamber.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]

inductive Jog (S : FieldSetup F)
| still
| cross (s r : Bool)
| cw (s r : Bool) (i : S.Leg)
| ccw (s r : Bool) (i : S.Leg)

namespace Jog

open Scope Quake

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def Links (J : S.Jog) (q q' : l.Quake) : Prop :=
  match J with
  | .still => q = q'
  | .cross s r => q.shape.Ordinary ∧ q.Same s q' r
  | .cw s r i => q.shape.Ordinary ∧ q'.shape.Ordinary ∧ Rotate i q s q' r
  | .ccw s r i => q.shape.Ordinary ∧ q'.shape.Ordinary ∧ Rotate i q' r q s

def Rel (J : S.Jog) {q q' : l.Quake} (x : q.Pair) (y : q'.Pair) : Prop :=
  x.label = y.label ∧ match J with
  | .still => HEq x y
  | .cross s r => Ident (x.string s) (y.string r)
  | .cw s r i => Rolls i (x.string s) (y.string r)
  | .ccw s r i => Rolls i (y.string r) (x.string s)

end Jog

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
