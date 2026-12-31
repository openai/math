module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.Endpoint

/-!
# Purity endpoint

P7 constituents, theorem 'Purity', including the sampling generalization,
with hypotheses and terminology as in `OAI.NumberTheory.Langlands.Endpoint`.
See also `FRep.Weight` for properties of the purity notion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

set_option autoImplicit false

open FRep

def Purity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (a : TraceMember F) (E : IntermediateField ℚ (AlgClosure ℚ)) (β : ℝ),
  (a.X.ArithmeticBound a.ι E β ∨ a.X.SparseArithmeticBound a.ι E β) →
  Tested a a ∧
    ∀ b, Tested a b →
      -- canonical decomposition, moduli and characterization, finite and
      -- real-coefficient conclusions, weights of generated simples:
      b.X.Weighted b.ι E β ∧
      -- integral-coefficient conclusion also in coefficient terms:
      (∀ w v, b.X.BigGood v → ∀ n, ∃ x ∈ E, IsIntegral ℤ x ∧
        ((b.X.weightBlock w).charpoly v.aFrob).coeff n = b.ι x) ∧
      -- weight preserved on corresponding labels:
      ∀ c, Tested a c →
        ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K),
          ∀ {V W}, (b.X.galRes f).LabelsAgree b.ι (c.X.galRes f) c.ι V W →
            ∀ w, V.GoodWeight w ↔ W.GoodWeight w

end OAI.NumberTheory.Langlands.WeightMonodromy
