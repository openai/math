module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Base
public import OAI.NumberTheory.Langlands.SU2.Poisson

/-!
# The local contact laws (statements)
P2.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
open _root_.MeasureTheory

variable (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Archimedean bound (fc:localu:real). -/
def RealBound : Prop :=
  let s := {g : D | 0 < time g}
  lam.restrict s ≤ (vol.restrict s).withDensity
    (fun g => ENNReal.ofReal (((1 - Real.exp (-time g / 2)) ^ 2)⁻¹))

variable {D} {G : Type} [Group G] [TopologicalSpace G]

omit [Group G] [TopologicalSpace G] in
/-- Predicted base mass on a slice of time t ≥ 0. -/
def baseSlice (σ : SU2 → G) (q : D → G) (t : ℝ) : Measure D :=
  (vol.restrict {g | time g = t}).withDensity
    (fun g => ENNReal.ofReal (SU2.poissonPush σ (Real.exp (-t / 2)) (q g)))

structure SliceLaw (σ : SU2 →ₜ* G) (q : D →ₜ* G) : Prop where
  surj_sigma : Function.Surjective σ
  surj_q : ∀ g, ∃ d ∈ kerTime D, q d = g
  pos (t : ℝ) (ht : 0 < t) :
    lam.restrict {g | time g = t} = baseSlice σ q t
  off_ker :
    lam.restrict {g | time g = 0 ∧ q g ≠ 1} =
      (baseSlice σ q 0).restrict {g | q g ≠ 1}
  lower : (baseSlice σ q 0).restrict {1}ᶜ ≤ lam

variable (D)

/-- Finite contact law (fc:localu:finite). The compact Hausdorff quotient G
of SU2 is necessarily of one of the three prescribed types. -/
def FiniteLaw : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G)
    (_ : IsTopologicalGroup G) (_ : T2Space G)
    (σ : SU2 →ₜ* G) (q : D →ₜ* G), SliceLaw σ q

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
