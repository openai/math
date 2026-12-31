module

public import OAI.NumberTheory.Langlands.LocalDefs
public import OAI.NumberTheory.Langlands.ProlongExists
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Euler data of a motion parameter

Geometric convention: no contragredient incorporated at global level.
Pair with test taking the dual character.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

/-- Chosen finite local extended Weil groups. -/
abbrev stdW (ι : ClosureHom ℚ F) (v : FinPlace F) :=
  (Prolong.std K ι v).W

namespace Param

variable {K} (E : Param (ZF K ι))

/-- The family of full local parameters. -/
def fullFamily : ParamFamily F (stdW K ι) where
  dim := E.dim
  finite v := E.comp (Prolong.std K ι v).locFin
  infinite v := E.comp (Prolong.std K ι v).locInf

theorem fullFamily_compatibleDim : E.fullFamily.CompatibleDim :=
  ⟨fun _ => E.dim_comp _, fun _ => E.dim_comp _⟩

/-- Euler data of a motion parameter, geometric convention. -/
def fullEuler : EulerData F := E.fullFamily.euler

theorem fullEuler_roots (v : FinPlace F) :
    E.fullEuler.roots v = (E.comp (Prolong.std K ι v).locFin).eulerRoots := rfl

theorem fullEuler_arch (v : InfinitePlace F) :
    E.fullEuler.arch v = (E.comp (Prolong.std K ι v).locInf).shifts := rfl

theorem fullEuler_log_conductor :
    Real.log E.fullEuler.conductor = E.dim * Real.log |(discr F : ℝ)| +
      ∑ᶠ v : FinPlace F, (E.comp (Prolong.std K ι v).locFin).artin * v.logNorm :=
  E.fullFamily.log_euler_conductor

end Param

variable {K}

/-- Euler data of a unitary representation of a motion group. -/
abbrev URep.Class.euler (E : URep.Class (ZF K ι)) : EulerData F :=
  E.toParam.fullEuler
