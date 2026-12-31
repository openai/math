module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Rays
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.OrbitFinal
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealState
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Radial
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RayClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPWClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.EngineClosure

/-!
# Assembly of archimedean slit law
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

attribute [local instance] rowPW

/-- Available in every real experiment. -/
public theorem model_exists (E : Experiments D) (o : E.Ordinary) (e : E.Contact)
    (a : E.Adaptive) :
    ∃ (C : CG) (F : RealField D C.G) (c : ℝ → C.G) (d : UDual C.G → ℝ),
      F.n = localDim D ∧ Model E F c d := by
  obtain ⟨C,F,dim,pres,diag⟩ := real_state D E o e
  have good : F.kernel.Good E := ⟨pres,o⟩
  obtain ⟨c,ph,d,rad⟩ := good.radial (fun n => False.elim (n (realHyp D).period_eq))
  exact ⟨C,F,c,d,dim,o,a,pres,diag,ph,rad⟩

variable [IsCompactLie SU2]

public theorem orbit_if (focus : Focus) (rigidity : Rigidity) : OrbitTheorem := by
  intro D _ _ _ _ _ E o a G _ _ _ _ _ F pres diag c d ph rad
  exact Model.orbit (E:=E) (d:=d) ⟨o,a,pres,diag,ph,rad⟩ (rayTheorem Kernel.engine)
    focus rigidity (su_green_law poissonPW)

public theorem slit_of_orbit (orbit : OrbitTheorem) : RealSlitLaw := by
  intro D _ _ _ _ E real o e a
  have : AtInfinity D := ⟨real⟩
  obtain ⟨C,F,c,d,_,h⟩ := model_exists E o e a
  exact h.bound (orbit E o a F h.presents h.diagonal c d h.phase h.radial)
    (su_green_law poissonPW)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
