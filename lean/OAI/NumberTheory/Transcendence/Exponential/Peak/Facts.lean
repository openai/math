module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs

/-!
# Peak letter backing theorem

Summary statement for the constructions needed to interpret peak letters
of EP §R.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open AlgebraicGeometry Module Drive Peak

def PeakFacts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ι : Type) [DecidableEq ι] [Fintype ι],
    (∀ (G : AGp (Sp K)) (hg : G.Good) (r : ℕ) (j : (Fin r → ℤ) →+ G.ratPt),
      AGp.IsExp (G.exp (fiber K)) ∧
      Module.Free ℤ (G.Lambda j (fiber K)) ∧
      Module.Finite ℤ (G.Lambda j (fiber K)) ∧
      ∀ (h : Function.Bijective (AGp.Lambda.comparison G j (fiber K)))
        (d : Basis ι K G.ratLie), ∃ b, (Peak.mk G hg r j h b d).Adapted) ∧
    ∀ P : Peak K ι,
      (∃! V, P.IsLambda V) ∧ (∃! W, P.IsLetter W) ∧
      (∀ V, P.IsLambda V → Continuous V.gal) ∧
      (∀ W, P.IsLetter W → Continuous W.gal) ∧
      ∀ (n : ℕ) [NeZero n],
        (∀ x : ι → ZMod n, P.Rep x (P.grid x) (P.tag x) ∧ P.smallTag n (P.tag x)) ∧
        (∀ a u, n • a = P.jBar u ↔ ∃ x : ι → ZMod n, P.Rep x a u) ∧
        ∀ (x y : ι → ZMod n) (a b : P.Points) (u v : P.L),
          P.Rep x a u → P.Rep y b v →
            (x = y ↔ ∃ w, b = a + P.jBar w ∧ v = u + n • w)

end OAI.NumberTheory.Transcendence.Exponential
