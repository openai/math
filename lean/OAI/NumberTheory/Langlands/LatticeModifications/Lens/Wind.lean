module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens

/-!
# A two-fraction condition for issuance along lenses

This mild strengthening allows chaining the fractions without
having to assume that one can lift arbitrary arrows without denominators.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens

open Filter
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable (L : Lens e U e')

/-- Like `Issues`, allowing simultaneous issue for an endomorphism of the source
with the same denominator. -/
def Issues₂ (b : B.S.Region) (b' : ∀ i, (B' i).S.Region) : Prop :=
  ∀ {X Y : _} {X' Y' : _} (x : L.Cross X X') (y : L.Cross Y Y')
    (f : B.Arr X Y) (u : B.Arr X X), B.s.Supports b f → B.s.Supports b u →
    ∃ p g q, L.Sail x y f p g ∧ L.Sail x x u p q ∧
      ∀ i, (B' i).s.Supports (b' i) (p i) ∧ (B' i).s.Supports (b' i) (g i) ∧
        (B' i).s.Supports (b' i) (q i)

end OAI.NumberTheory.Langlands.LatticeModifications.Lens
