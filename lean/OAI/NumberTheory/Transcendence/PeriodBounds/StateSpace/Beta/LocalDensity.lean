module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# *Arithmetic estimates* §E.9: local density formula with a GL-invariant primitive

Applies to the tariff itself. We include both the Lie group version
(arbitrary action by linear changes of frame) and, for GL itself,
the explicit version using matrix coordinates and matrix exponential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceEnergy Vec Filter MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff Topology

namespace Vec

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- Ordinary left logarithmic derivative, for functions into units. -/
def leftLog (g : ℂ → Eˣ) (z : ℂ) : ℂ →L[ℝ] E :=
  (ContinuousLinearMap.mul ℝ E (g z)⁻¹.val).comp (fderiv ℝ (fun w => (g w).val) z)

/-- Density formula; here `act` is the orbit map, arbitrary outside units. -/
structure Dial.UnitsDensity {X : Type*} [MetricSpace X] (D : Dial E)
    (B : Form X) (x : X) (act : E → X) : Prop where
  speed (v : E) :
    Tendsto (fun h : ℝ ↦ dist x (act (NormedSpace.exp (h • v))) ^ 2 / h ^ 2)
      (𝓝[≠] 0) (𝓝 (D.p v v))
  density {s : Set ℂ} (hs : IsOpen s) (g : ℂ → Eˣ)
      (hg : ContDiffOn ℝ ∞ (fun z => (g z).val) s) :
    LocallyLipschitzOn s (fun z => act (g z).val) ∧
      ∀ᵐ z ∂volume.restrict s, D.At B (fun w => act (g w).val) z (leftLog g z)

end Vec

universe u v

structure StateSpace.Density [Digit] {A : Arena} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Form (StateSpace A t ι)) : Prop where
  orbit {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (C : Vec.Chart G E)
      (r : G →* (StateSpace A t ι ≃ᵢ StateSpace A t ι))
      (hr : ∀ a, ∃ M : Matrix ι ι ℝ, M.det ≠ 0 ∧ ⇑(r a) = act M)
      (x : StateSpace A t ι) (hx : ∃ K, ∃ s ∈ 𝓝 (C.coord 1 1),
        LipschitzOnWith K (fun z ↦ r ((C.coord 1).symm z) x) s) :
    ∃ D, C.Formula B x (fun a ↦ r a x) D
  gl (x : StateSpace A t ι)
      (hx : ∃ K, ∃ s ∈ 𝓝 (1 : Matrix ι ι ℝ), LipschitzOnWith K (fun M ↦ x.act M) s) :
    ∃ D : Dial (Matrix ι ι ℝ), D.UnitsDensity B x (fun M ↦ x.act M)

structure StateOrbitCost : Prop where
  density [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι] (B : Form (StateSpace A t ι))
      (hB : B.Valid) (h : ∀ M : Matrix ι ι ℝ, M.det ≠ 0 → B.MapsTo B (StateSpace.act M)) :
    StateSpace.Density.{u,v} B

end OAI.NumberTheory.Transcendence.PeriodBounds
