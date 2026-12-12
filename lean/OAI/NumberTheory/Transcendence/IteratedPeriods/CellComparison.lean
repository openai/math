module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

/-!
# Field differentials of geometric cohomology

The generators are framed cohomologies of complex algebraic pairs.
Conjugation preserves the de Rham frame and may change the Betti frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials

open AlgebraicGeometry Groups Matrix

/-- GeneratedCohomology with comparison for its σ-conjugate.
Frames r are any pair of a rational Betti and
a de Rham basis. Take also frames q for the conjugate embedding,
with the same de Rham basis.
-/
inductive CellComparison (σ : GalC) :
    ∀ {n : Type} [DecidableEq n] [Fintype n], HodgeSystem n → GL n ℂ → Prop
  | cell {n : Type} [DecidableEq n] [Fintype n] {k : Type} [Field k]
      {s t : k →+* ℂ} {Z : Cell (SchFT k)} {i : ℤ}
      (r : Z.Frames s i n) (q : Z.Frames t i n) :
      σ.toRingHom.comp s = t → r.d = q.d → CellComparison σ (r.arch ⊤) q.period

/-- Field differentials of periodField, for actual cohomology. -/
structure CellComparisonTheorem : Prop extends ComparisonTheorem CellComparison where
  frames : Cell.Frames.Existence

end OAI.NumberTheory.Transcendence.IteratedPeriods.FieldDifferentials
