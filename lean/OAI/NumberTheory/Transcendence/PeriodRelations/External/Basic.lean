module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Computation

/-!
# External polynomial-time specifications

A thin layer over Polytime.Core to make our external computation claims easy to read.
Descriptions made out of words, integers, pairs, lists etc. specify sets of words.
Everything needed is here + Polytime.Core.

*Token* = word task = essentially a predicate on tree words (`PTask.accepts`).
Tree words are binary trees built from nil and pair, one bit per constructor.
See `PWord.bits`. A list is nested pairs ending in nil.

A typical claim might say:

    ∃ f : Solver,
      ∀ (x : ℚ) (n : ℕ),
        0 < x →
        f.does (rational x ⊞ₜ unary n)
          (GIVE y : ℤ, requiring (good x y n) (integer y))

That is, there is a polynomial-time algorithm. Given a positive rational x
and n in unary, it outputs an integer y satisfying ... . Rational numbers use
signed (sign bit iff negative) binary numerators and positive binary denominators,
in lowest terms, with little endian minimal binary (`Nat.bits`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.External

open Polytime

/-- Token: a predicate on binary-tree words. -/
abbrev Token := PTask wₚ

/-- Unary: list of n nils. -/
abbrev unary (n : ℕ) : Token := Get n
/-- Minimal little-endian binary, list of unary bits. -/
abbrev binary (n : ℕ) : Token := Bits n
/-- Sign bit (negative?) + binary absolute value. -/
abbrev integer (n : ℤ) : Token := Get n
/-- Integer numerator + binary denominator (ℚ num, den). -/
abbrev rational (x : ℚ) : Token := Get x
/-- Truth value (unary 1 true, unary 0 false). -/
abbrev yesno (p : Prop) : Token := Get p

abbrev pair (a b : Token) : Token := a ⋏ₚ b
scoped infixr:67 " ⊞ₜ " => pair
abbrev emptyToken : Token := Get PWord.nil

/-- `a` constrained by condition `p` on valid inputs/outputs (no proof encoded). -/
abbrev requiring (p : Prop) (a : Token) : Token := Ensure p a

/- `GIVE x, A` means encode A for some x (only A encoded).
Binder sugar as SOMEP. Warning re capture: multi-binder types copied. -/

scoped macro "GIVE " bs:ebinders ", " A:term : term => do
  return ⟨← expandEBinders ``SomeP bs A⟩

/-- Tagged union: pair consisting of a bit (0 left, 1 right), and the word. -/
def choice (a b : Token) : Token :=
  GIVE c : Bool, Get c ⊞ₜ (if c then b else a)

/-- List of words. -/
abbrev many (ts : List Token) : Token := PackListP ts

/-- List in order. -/
def array {n : ℕ} (ts : Fin n → Token) : Token := many (List.ofFn ts)

/-- Each once, any order. -/
def bag {α : Type*} (f : α → Token) (s : Finset α) : Token :=
  GIVE l : List α, requiring ((l : Multiset α) = s.val) (many (l.map f))

/-- A deterministic polynomial-time algorithm (via Cobham style bounded iteration). -/
structure Solver where
  run : PWord → PWord
  quick : Quick run

/-- The algorithm solves the task: on every input word returns some output word. -/
def Solver.does (s : Solver) (input output : Token) : Prop :=
  ∀ w, input.accepts w → output.accepts (s.run w)

/-- For an extra charge b, output "none" if b greater than cap, and
"some result" otherwise. None coded nil, some as pair (nil, result). -/
def capped (cap b : ℕ) (t : Token) : Token :=
  if b ≤ cap then emptyToken ⊞ₜ t else emptyToken

/-- An output-sensitive solver. The extra charge is not required as input.

Run the meter solver with cap 0,1,2,..., stopping at the first result.
`Meter.does b` guarantees success within cap b, thus polynomial time in the
input plus b. One can also test whether b lies within any cap, in polynomial
time in input plus cap. -/
structure Meter where
  solver : Solver

def Meter.does (m : Meter) (b : ℕ) (input output : Token) : Prop :=
  ∀ cap, m.solver.does (unary cap ⊞ₜ input) (capped cap b output)

end OAI.NumberTheory.Transcendence.PeriodRelations.External
