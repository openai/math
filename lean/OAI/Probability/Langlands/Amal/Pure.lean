module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.CategoryTheory.Langlands.TensorBifunctor

/-!
# Purity criterion for tensor law realization
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C M : Ac.{0}} [Abel M] [Measured M]

/-- The tests on right positions have undisturbed rank on *both* the restriction and
the quotient by any PP cut on the left positions. -/
structure Pure (F : AF C M) (H : BiAF C C M) : Prop where
  sub {X Y Z U V : C} (f : Mor X Z) (g : Mor Y Z) (h : Mor U V) :
    (len M).rk (((H.right U).preRange f g).incl ≫ₐ H.map (aid X) h) =
      (len M).sb (F.preRange f g) * (len M).rk (F.map h)
  quo {X Y Z U V : C} (f : Mor X Z) (g : Mor Y Z) (h : Mor U V) :
    (len M).rk (H.map (aid X) h ≫ₐ ((H.right V).preRange f g).proj) =
      (len M (F X) - (len M).sb (F.preRange f g)) * (len M).rk (F.map h)

structure PureTensor [Tensor C] (F : AF C M) : Prop
    extends Pure F ((tensorBi C).post F) where
  unit : len M (F (tUnit C)) = 1

/-- A pure rank law can be read off in an actual measured tensor category. -/
class TensorLawAPI : Prop where
  realize {C M : Ac.{0}} [Tensor C] [Abel M] [Measured M]
      (F : AF C M) (hF : PureTensor F) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (i : TFun C D), i.toAF.Generates ∧
        ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (i.map f) = (len M).rk (F.map f)

end OAI.Probability.Langlands.Amal
