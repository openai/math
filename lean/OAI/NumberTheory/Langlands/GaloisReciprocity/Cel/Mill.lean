module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Reading
public import OAI.Analysis.Langlands.Conv

/-!
# Convolution algebra constructor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [Group X]

class Mill (R : X → X → Prop) where
  μ : Measure X
  [invar : μ.IsMulLeftInvariant]
  [translations : AEMeasurableLeftTranslations μ]
  [fin : IsFiniteMeasureOnCompacts μ]
  [sfin : SFinite μ]
  closed (f g : Reading R) ⦃x y⦄ : R x y → mulConv μ f g x = mulConv μ f g y

attribute [instance] Mill.invar Mill.translations Mill.fin Mill.sfin

namespace Reading

variable [BorelSpace X] [IsTopologicalGroup X] [SecondCountableTopology X]
  {R : X → X → Prop} [Mill R]

instance : Mul (Reading R) where
  mul f g := mk (mulConv (Mill.μ R) f g) (f.signal.mulConv g.signal) (Mill.closed f g)

lemma coe_mul (f g : Reading R) : ⇑(f * g) = mulConv (Mill.μ R) f g := rfl

instance : NonUnitalRing (Reading R) where
  left_distrib f g h := DFunLike.coe_injective (mulConv_add f.signal g.signal h.signal)
  right_distrib f g h := DFunLike.coe_injective (add_mulConv f.signal g.signal h.signal)
  zero_mul _ := DFunLike.coe_injective (zero_mulConv _ _)
  mul_zero _ := DFunLike.coe_injective (mulConv_zero _ _)
  mul_assoc f g h := DFunLike.coe_injective (mulConv_assoc f.signal g.signal h.signal)

instance : IsScalarTower ℂ (Reading R) (Reading R) where
  smul_assoc _ _ _ := DFunLike.coe_injective (smul_mulConv ..)

instance : SMulCommClass ℂ (Reading R) (Reading R) where
  smul_comm _ _ _ := DFunLike.coe_injective (mulConv_smul ..).symm

instance : IsScalarTower ℝ (Reading R) (Reading R) where
  smul_assoc c x y := by simpa using smul_mul_assoc (c : ℂ) x y

instance : SMulCommClass ℝ (Reading R) (Reading R) where
  smul_comm c x y := by simpa using smul_comm (c : ℂ) x y

lemma conj_mul (f g : Reading R) : star (f * g) = star f * star g := by
  ext x
  simp [coe_mul, mulConv_apply, ← integral_conj]

def mean : Reading R →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂Mill.μ R
  map_add' f g := integral_add f.signal.integrable g.signal.integrable
  map_smul' c f := integral_smul c ⇑f

lemma mean_mul (f g : Reading R) : mean (f*g) = mean f * mean g :=
  integral_mulConv f.signal g.signal

lemma mean_star (f : Reading R) : mean (star f) = conj (mean f) := integral_conj

end Reading

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
