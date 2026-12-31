module

public import OAI.NumberTheory.Langlands.Numeric
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Branch
public import OAI.NumberTheory.Langlands.Price.SeqDefs

/-!
# Static assessment of a sequence

For one evaluation at one side of the peak, package the assertions of
SRC and normalized evaluation on the apex.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Lab _root_.CategoryTheory


inductive Side | X | Y
  deriving DecidableEq

def Score.panel (s : Score) : Side → Bivar
  | .X => s.X
  | .Y => s.Y

/-- Assertions for a static evaluation.
`b` is total static width, `s` an already fixed score,
`k` is the normalization, including aperture to the d.
`fare z`, `charge` are not normalized. -/
structure Answer (K : Key) (inp : ℂ → Fare) (s : Score)
    (i : Side) (a b k : ℝ) (fare : ℂ → Fare) (charge : ℂ) : Prop where
  rates (z : ℂ) : 0 < z.im → s.Rates K inp a b z (k⁻¹ • fare z)
  panel : k⁻¹ • charge = ev (s.panel i) a b

namespace Branch

variable {ι σ : Type} {S : Test ι} {L : Lab σ} (B : Branch S L)

/-- Static evaluation assertions for a representation-valued sequence.
Measured in the deferred face, not in the full tester. -/
def Assessed (H : σ → ℚ) (M : Metal)
    (K : Key) (inp : ℂ → Fare) (s : Score)
    (i : Side) (a b k : ℝ) (X : Diag seq (S.Rep M.C)) : Prop :=
  ∀ f, ∃ Y, ∃ (u : (B.showRep M f).rep.comp X ⟶ Y),
    (B.primary H M f Complex.I).SRC u ∧
    Answer K inp s i a b k
      (fun z => (B.primary H M f z).fare (Y.ob 0)) (B.bill M f (Y.ob 0))

end Branch

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
