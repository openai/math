module

public import OAI.NumberTheory.Langlands.EulerBasic
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI

/-!
# Operations on full Euler data
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Param

open _root_.NumberField ParamFamily

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (X Y : Param (ZF K ι))

theorem fullFamily_zero :
    (0 : Param (ZF K ι)).fullFamily = 0 := by
  apply ParamFamily.ext <;> simp [fullFamily, funext_iff]

theorem fullFamily_add :
    (X + Y).fullFamily = X.fullFamily + Y.fullFamily := by
  apply ParamFamily.ext <;> simp [fullFamily, funext_iff]

theorem fullFamily_one :
    (1 : Param (ZF K ι)).fullFamily = 1 := by
  apply ParamFamily.ext <;> simp [fullFamily, funext_iff]

theorem fullFamily_mul :
    (X * Y).fullFamily = X.fullFamily * Y.fullFamily := by
  apply ParamFamily.ext <;> simp [fullFamily, funext_iff]

theorem fullFamily_dual :
    X.dual.fullFamily = X.fullFamily.dual := by
  apply ParamFamily.ext <;> simp [fullFamily, funext_iff, dual_comp]

theorem fullFamily_twist [FullLocalBasic K] (s : ℂ) :
    (X.twist s).fullFamily = X.fullFamily.twist s := by
  exact ParamFamily.ext (dim_twist ..)
    (funext fun v => comp_twist _ _ _ (Prolong.std K ι v).locFin_time)
    (funext fun v => comp_twist _ _ _ (Prolong.std K ι v).locInf_time)


variable [EulerTheory]

theorem fullEuler_zero :
    (0 : Param (ZF K ι)).fullEuler = 1 := by
  rw [fullEuler, fullFamily_zero]
  exact eulerLaws.euler_zero

theorem fullEuler_dual (hu : X.Unitary) :
    X.dual.fullEuler = X.fullEuler.bar := by
  rw [fullEuler, fullFamily_dual]
  exact eulerLaws.euler_dual hu.fullFamily

variable [FullLocalBasic K]

theorem fullEuler_twist (s : ℂ) :
    (X.twist s).fullEuler = X.fullEuler.translate s := by
  rw [fullEuler, fullFamily_twist]
  exact eulerLaws.euler_twist _ (q_stdW K ι) s

variable [PrimeDistribution K]

theorem fullEuler_add :
    (X + Y).fullEuler = X.fullEuler * Y.fullEuler := by
  rw [fullEuler, fullFamily_add]
  exact eulerLaws.euler_add X.fullFamily_almostUnramified Y.fullFamily_almostUnramified

theorem fullEuler_finite_support :
    (Function.support (fun v : FinPlace F =>
      (X.fullFamily.finite v).artin)).Finite :=
  eulerLaws.finite_support_artin X.fullFamily_almostUnramified

theorem fullEuler_conductor :
    X.fullEuler.conductor = |(discr F : ℝ)| ^ X.dim *
      ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (X.fullFamily.finite v).artin :=
  eulerLaws.conductor_eq X.fullFamily_almostUnramified

end OAI.NumberTheory.Langlands.Param
