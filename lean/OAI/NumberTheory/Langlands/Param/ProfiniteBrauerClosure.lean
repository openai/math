module

public import OAI.NumberTheory.Langlands.Param.ProfiniteBrauer
import OAI.NumberTheory.Langlands.Param.FiniteBrauerImpl
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Finite Brauer criterion for parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

universe u

theorem finiteBrauer : FiniteBrauer.{u} where
  criterion G _ _ _ _ Q h0 ha hi :=
    finite_brauer_induction Q h0 ha (fun H _ P hd => by
      rw [eq_lineUnit_of_dim_eq_one hd]
      exact hi H (isOpen_discrete _) _)

end OAI.NumberTheory.Langlands.Param
