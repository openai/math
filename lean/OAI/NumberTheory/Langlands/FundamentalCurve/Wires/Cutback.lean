module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-!
# Cutback interface for kernel splittings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

/-- Enough transverse projections for kernel forks at empty arena. -/
structure Cutback (W : Wires A k) : Prop where
  cancel {X Y Z U : W.C} {f : Mor X Y} {p : Mor Y Z} (g : Mor U X) :
    W.rank (f ≫ₐ p) = W.rank f → g ≫ₐ f ≫ₐ p = 0 → g ≫ₐ f = 0
  trim {X Y : W.C} (f : Mor X Y) :
    ∃ (S Q : W.C) (p : Mor (Y ⊗ₒ S) Q),
      W.size S = 1 ∧ W.rat p ∧ W.size Q = W.rank f ∧
      W.rank (f ▷ₐ S ≫ₐ p) = W.rank f
  fill {X Y : W.C} (g : Mor X Y) (h : W.rank g = W.size Y) :
    ∃ (S K : W.C) (q : Mor (X ⊗ₒ S) K) (i : IsoA (X ⊗ₒ S) (bip K (Y ⊗ₒ S))),
      W.size S = 1 ∧ W.rat q ∧ i.hom = bip.lift q (g ▷ₐ S)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
