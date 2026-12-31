module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite extensions are local fields
-/

public section

namespace OAI.NumberTheory.Langlands

theorem IsArch.of_extension (K L : Type)
    [NormedField K] [IsArch K] [NormedField L] [Algebra K L] [NormSMulClass K L] :
    IsArch L where
  norm_nat n := by rw [← map_natCast (algebraMap K L), norm_algebraMap'', IsArch.norm_nat]

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

theorem LocalFld.of_finiteDimensional (L : Type) [NontriviallyNormedField L] [Algebra K L]
    [NormSMulClass K L] [FiniteDimensional K L] : LocalFld L where
  toCharZero := charZero_of_injective_algebraMap (algebraMap K L).injective
  toLocallyCompactSpace := .of_finiteDimensional_of_complete K L
  normalized := by
    rcases LocalFld.normalized (K := K) with h | ⟨h, p, hp⟩
    · exact .inl (.of_extension K L)
    · let := toNormedAlgebra K L
      refine .inr ⟨.of_normedAlgebra K, p, ?_⟩
      rwa [← map_natCast (algebraMap K L), norm_algebraMap'']

variable {K}

instance {L : Type} [NormedField L] [Algebra K L] [NormSMulClass K L]
    (E : IntermediateField K L) [FiniteDimensional K E] : LocalFld E :=
  .of_finiteDimensional K E

end OAI.NumberTheory.Langlands
