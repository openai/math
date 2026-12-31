module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Stage

/-!
Unary probes on ordinary labels ("wings").

Given a string and an arbitrary offset mask, a small family of probes
can see every point of the mask box at a requested depth, by reaching
their top fee. And they only come close to that fee (within a requested
payment) when a slight enlargement of the box can be reached by an
allowed motion.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

variable (u : l.Quake)

structure Spot where
  fee : u.Pair → ℝ
  top : ℝ

variable (G : u.Pair → u.Pair → Prop) (salt : (u.Pair → ℝ) → Prop)

structure Spot.InFocus {u : l.Quake} (G : u.Pair → u.Pair → Prop) (salt : (u.Pair → ℝ) → Prop)
    (w : Wing u) (a p : ℝ) (j : Spot u) : Prop where
  salty : salt j.fee
  high : p ≤ j.top
  bound x : j.fee x ≤ j.top
  spot x : j.top - p < j.fee x → ∃ x' ∈ w.tube a, G x x'

structure Menu : Prop where
  zero : salt 0
  probe (w : Wing u) {a b p : ℝ} (ha : 0 < a) (hb : a < b) (hp : 0 < p) :
    ∃ L : Finset (Spot u), (∀ j ∈ L, Spot.InFocus G salt w a p j) ∧
      ∀ x ∈ w.tube b, ∃ j ∈ L, j.fee x = j.top

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
