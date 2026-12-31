module

public import OAI.NumberTheory.Langlands.Param.GammaLines
public import OAI.NumberTheory.Langlands.LocalTateAPI

/-!
# Archimedean gamma factor and Tate's gamma
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (χ : LocalChar K)

theorem archL_toParam : χ.toParam.archL = χ.L := by
  rw [Param.archL, shifts_toParam, L_arch]

theorem epsilon_arch_eq [LocalTateAt K] :
    χ.epsilon (stdCharacter K) = MerUnits.const χ.toParam.archEps := by
  rw [LocalTateAt.epsilon_arch, archEps_toParam]

theorem archGamma_toParam [LocalTateAt K] :
    χ.toParam.archGamma = χ.gamma (stdCharacter K) := by
  rw [gamma_eq, epsilon_arch_eq, Param.archGamma, dual_toParam, archL_toParam, archL_toParam]

end OAI.NumberTheory.Langlands.LocalChar
