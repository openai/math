module

public import OAI.NumberTheory.Langlands.TimeDefs
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.LocalWeil.Topology

/-!
# Time on archimedean Weil groups
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open HasTime

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

instance : HasTime (LocalWeil K) where
  time w := (ntime K w).toAdd
  time_mul _ _ := by simp
  continuous_time := (ntime K).continuous
  compact_time a b :=
    (isProperMap_ntime K).isCompact_preimage (K := Multiplicative.toAdd ⁻¹' Set.Icc a b)
      (isCompact_Icc (a := a) (b := b))
  exists_pos := by
    refine ⟨ofComplex K (Units.mk0 (2 : ℂ) (by norm_num)), ?_⟩
    rw [ntime_ofComplex, Units.val_mk0]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem time_arch (w : LocalWeil K) : time w = (ntime K w).toAdd := rfl

@[simp] theorem time_ofComplex (z : ℂˣ) : time (ofComplex K z) = 2 * Real.log ‖(z : ℂ)‖ :=
  ntime_ofComplex K z

@[simp] theorem time_j : time (j K) = 0 := by simp [time_arch]

end OAI.NumberTheory.Langlands.LocalWeil
