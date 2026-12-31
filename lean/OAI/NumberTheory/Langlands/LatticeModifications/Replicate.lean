module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.MixerLens

/-!
# Reissuing coupons on inventory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter Supply PIT
open scoped Ac

section
variable {N : Ac.{0}} [Tensor N] {r r' : Graded N Grade}

/-- Literal reissue of sparks (same multiplier, up to grade equality). -/
def ButtonPass.Replicates (p : ButtonPass r) (B : Tokens) (p' : ButtonPass r') :=
  ∀ A ⊆ B, ∀ v, p A v → ∃ v', ArrowEq v.val v'.val ∧ p' A v'

end

namespace Lens.Grade
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'}
variable {r : Graded B.N PIT.Grade} {r' : ∀ i, Graded (B' i).N PIT.Grade}
variable (g : L.Grade r r')

def Replicates (A : Tokens) (p : ButtonPass r) (p' : ∀ i, ButtonPass (r' i)) :=
  ∀ X ⊆ A, ∀ v, p X v →
    ∃ v', g.MoverRel v v' ∧ ∀ᶠ i in U.f, p' i X (v' i)

end Lens.Grade
end OAI.NumberTheory.Langlands.LatticeModifications
