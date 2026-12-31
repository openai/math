module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Peak
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Law

/-!
# Interfaces for obtaining waves and rods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]

open Kernel

/-- Alias set. -/
def aliasSet (F : RealField D G) : Set G :=
  {g | F.cost g 1 1 = 0}

structure Rays (F : RealField D G) (c : ℝ → G)
    (S : UDual G → Prop) (d : UDual G → ℝ) : Prop where
  wave : ∀ l, Wave S d (aliasSet F) (ray F c l)
  shell : ∀ l, Shell (ray F c l)
  symmetry : ∀ t, 0 < t → ∀ l g, ray F c l t g = ray F c l⁻¹ t g⁻¹

structure Model (E : Experiments D) (F : RealField D G)
    (c : ℝ → G) (d : UDual G → ℝ) : Prop where
  ordinary : E.Ordinary
  adaptive : E.Adaptive
  presents : F.kernel.Presents E
  diagonal : ∀ x, F.kernel.S 1 1 x x = lam.restrict off
  phase : Phase c
  radial : (F.kernel.twist c).Radial d

/-- The spectral waves and an averaged wave giving rods. -/
def RayTheorem : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    [AtInfinity D] (E : Experiments D)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [RowPW G]
    (F : RealField D G) (c : ℝ → G) (d : UDual G → ℝ), Model E F c d →
    ∃ S, Rays F c S d ∧ Peak S d (aliasSet F) ∧ ∃ f, Wave S d (aliasSet F) f ∧ Rods f

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
