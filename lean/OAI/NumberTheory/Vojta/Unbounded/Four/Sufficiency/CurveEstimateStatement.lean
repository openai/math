module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic
public import OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor

/-!
# Four terms on a non-exceptional curve

`Sufficiency` is the statement needed to show **sufficiency** of removing the
curves of the two exceptional types in Theorem C, abstracting from the
embedding in the plane. Use the tuple of coordinate ratios generating
the curve function field. The hypothesis says that the geometric genus
is at least two or that the log genus `2 * g - 2 + r`, times the factor
`c`, strictly exceeds the degree. We require the values of the coordinates
to lie in `E`, but it's immaterial here if `E` does not contain a fixed
field of definition of the curve itself. Values at poles are declared
zero; such points (as well as those where a coordinate vanishes) are
absorbed in the constant.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

@[expose] public def Sufficiency : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F]
    (x : Fin 4 → F), (∀ i, x i ≠ 0) →
    IntermediateField.adjoin K (Set.range x) = ⊤ →
    ∀ c : ℝ, 0 < c →
    (2 ≤ genus F ∨
     (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks x).ncard)) →
    ∀ u : ℝ, 0 < u → ∃ C : ℝ,
      ∀ (P : Place F) (E : Num) [NumberField E],
        (∀ i, P.res (x i) ∈ E) →
        hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ x) + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded.Four
