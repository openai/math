module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.ExcessStatement
public import OAI.NumberTheory.Vojta.Unbounded.Four.Necessity.Dyadic

/-!
# Common setup for the two low genera

For genus zero:
* `t` parametrizes the curve, seeking to put as many marks as possible at
  0,∞; `S` is the set of marks not handled this way. `x` will be 1/(t−1)
  with `O` at t=1.
* The "opposition" `j` will be identity.

For genus one:
* `t` = 1 does nothing; `S` is all marks. `x` is the x-coordinate in
  a Weierstrass model with `O` at infinity.
* `j` will negate the y-coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Necessity

open Filter

variable {F : Type} [Field F] [Algebra K F]

structure Setup (f : Fin 4 → F) (c : ℝ) where
  O : Place F
  t : F
  t_ne : t ≠ 0
  x : F
  poles_x : poles x ≤ Finsupp.single O 2
  S : Finset (Place F)
  origin : S.Nonempty → O ∈ S
  cover : marks f ⊆ marks ![1, t] ∪ S
  cost : c * S.card ≤ deg (lineDiv f)
  -- Opposition
  j : Place F ≃ Place F
  σ : F ≃ₐ[K] F
  σt : σ t = t
  σx : σ x = x
  ord_j (Q) (z) : (j Q).ord z = Q.ord (σ z)
  res_j (Q) (z) : (j Q).res z = Q.res (σ z)
  pair (Q) : ∃ z, divs z = Finsupp.single Q 1 + Finsupp.single (j Q) 1 - Finsupp.single O 2
  -- The high-contact points
  P : ℕ → Place F
  a : ℕ
  power (n) : (P n).res t = (a : K) ^ ((2 : ℕ) ^ n)
  fast : Fast (fun n => (P n).res x)
  fixed : ∃ (E : Num) (_ : FiniteDimensional ℚ E) (T : Set F),
    IntermediateField.adjoin K T = ⊤ ∧ ∀ n, ∀ z ∈ T, (P n).res z ∈ E ∧ (j (P n)).res z ∈ E

end OAI.NumberTheory.Vojta.Unbounded.Four.Necessity
