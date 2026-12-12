module

public import OAI.NumberTheory.Transcendence.Arith.Exponent.Defs
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith

/-!
# The irrationality exponent: statements

Identification with both the degree-one Mahler exponent plus one,
and the supremal `LiouvilleWith` parameter.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith

structure FirstFormula : Prop where
  one_add (x : ℝ) : irrationalityExponent x = 1 + mahlerExponent x 1
  liouville (x : ℝ) :
    irrationalityExponent x = ⨆ p : ℝ, ⨆ (_ : LiouvilleWith p x), (p : EReal)

end OAI.NumberTheory.Transcendence.Arith
