module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read.Orbit
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Classification
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PrimeClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.EngineClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPWClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Finite
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.OrbitClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Slit

/-!
# Reading the state results
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Kernel Horizon

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Finite case: adjusted models exist and have adaptive interpolation. -/
theorem prime (E : Experiments D) (h : FiniteHyp D)
    (o : E.Ordinary) (b : E.Branched) (a : E.Adaptive) :
    ∃ (C : CG) (K : Kernel D C.G), ∃ q c d q' σ,
      K.Classification E q c d q' σ ∧
      ∀ B : Board, Interpolates (B.book (K.twist c)) := by
  obtain ⟨C,K,q,c,d,q',σ,r⟩ := prime_result Kernel.engine angularFinite poissonPW E h o b a
  exact ⟨C,K,q,c,d,q',σ,r,fun B => adapt B o a r.new_presents⟩

/-- Orbit law in any adjusted model. -/
theorem orbit [AtInfinity D] (E : Experiments D) (C : CG) (F : RealField D C.G)
    (c : ℝ → C.G) (d : UDual C.G → ℝ) (m : Model E F c d) : HatResult F c d E :=
  hat_of_orbit m (orbitTheorem E m.ordinary m.adaptive F m.presents m.diagonal c d
    m.phase m.radial)

/-- Real case: adjusted models exist and have orbit and adaptive interpolation laws. -/
theorem arch (E : Experiments D) (h : RealHyp D)
    (o : E.Ordinary) (e : E.Contact) (a : E.Adaptive) :
    letI : AtInfinity D := ⟨h⟩
    ∃ (C : CG) (F : RealField D C.G) (c : ℝ → C.G) (d : UDual C.G → ℝ),
      F.n = localDim D ∧ Model E F c d ∧ HatResult F c d E ∧
      ∀ B : Board, Interpolates (B.book (F.kernel.twist c)) := by
  have : AtInfinity D := ⟨h⟩
  obtain ⟨C,F,c,d,dim,m⟩ := model_exists E o e a
  have result := orbit E C F c d m
  exact ⟨C,F,c,d,dim,m,result,fun B => adapt B o a result.presents⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
