module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Integral action

For a map from a number field `K` to an ultrametric local field `L`, in particular
for the completion at a finite place, we give the action of `𝓞 K` on
`integers L`.
-/

@[expose] public section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.integers

variable {K L : Type} [Field K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [Algebra K L]

lemma algebraMap_int_mem (x : 𝓞 K) :
    algebraMap (𝓞 K) L x ∈ integers L := by
  have hi : IsIntegral ℤ (algebraMap (𝓞 K) L x) :=
    x.property.map (IsScalarTower.toAlgHom ℤ K L)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hi.tower_top (A := integers L))
  rw [← hy]
  exact y.property

-- Restrict to local fields to avoid e.g. the case where `integers L`
-- could already be a K-algebra.
instance integralAlgebra [NumberField K] [LocalFld L] : Algebra (𝓞 K) (integers L) :=
  ((algebraMap (𝓞 K) L).codRestrict (integers L) algebraMap_int_mem).toAlgebra

variable [NumberField K] [LocalFld L]

lemma coe_algebraMap_int (x : 𝓞 K) :
    (algebraMap (𝓞 K) (integers L) x : L) = algebraMap K L x := rfl

instance : IsScalarTower (𝓞 K) (integers L) L :=
  .of_algebraMap_eq fun _ => rfl

instance : FaithfulSMul (𝓞 K) (integers L) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr fun _ _ h =>
    Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))

instance {F : Type} [Field F] [NumberField F] [Algebra F K] [Algebra F L]
    [IsScalarTower F K L] :
    IsScalarTower (𝓞 F) (𝓞 K) (integers L) :=
  .of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply F K L x)

instance {M : Type} [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra L M] [NormSMulClass L M] [Algebra K M] [IsScalarTower K L M] :
    IsScalarTower (𝓞 K) (integers L) (integers M) :=
  .of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply K L M x)

end OAI.NumberTheory.Langlands.integers
