module

public import OAI.NumberTheory.Langlands.OC.Rods

/-!
# Matrix-equivalence by bounded factors

The local image length proof works uniformly for these witnesses; this
includes ordinary elementary divisors and singular values.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.OC

variable {s : Scale} {X Y Z : Space s} {R : Type} [SeminormedRing R]

/-- The matrix factors both ways with the diagonal, via factors of
limiting upper log-size ≤0. -/
structure StdDiag (m : Mat X Y R) (d : Rods Z R) : Prop where
  grade : X.grade = Z.grade
  forward : ∃ a b, Mat.AtMost a 0 ∧ Mat.AtMost b 0 ∧
    m = a.seq ((Rods.diag d).seq b)
  back : ∃ a b, Mat.AtMost a 0 ∧ Mat.AtMost b 0 ∧
    Rods.diag d = a.seq (m.seq b)

end OAI.NumberTheory.Langlands.OC
