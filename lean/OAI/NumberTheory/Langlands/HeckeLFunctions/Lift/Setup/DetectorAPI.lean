module

public import OAI.NumberTheory.Langlands.Hyper.Columns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Patterns
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.ReductionActual

/-!
# Output of the detector

Given tensor weight and the form anchor map, we detect both forms
and nuclear tensor labels. Moreover, given an attainment theorem
for a divisor weight, we construct column points with a disjointness
relation on the reduced lift extension such that self-disjointness
implies equality of the weights.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (Y : D.Test) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)

/-- Coupled labels. -/
abbrev coupling : (PSquare ℝ H × V) →ₗ[ℝ] U.ext.GL :=
  (U.family.pattern h).prodMap .id

/-- Reduced lifts at coupled labels. -/
abbrev Lo := U.red.L (U.coupling h)

/-- As a system. -/
abbrev loSys : Hyper.Sys ℝ D.Test where
  obj X := VAt (U.Lo h) X
  res := resm _
  res_id := resm_id _
  res_comp := resm_comp_apply _


/-- Detected by columns. -/
def Detected : Prop :=
  ∃ (C : Hyper.Columns D.J) (P : Hyper.Perp C (U.loSys h)),
    ∀ i x, P.rel i x x → wT x.val.1.1 = wP x.val.1.2

/-- Density by profiles with realizable weight. -/
def Tunable : Prop :=
  ∀ p, ∃ ρ : V, 0 ≤ ρ ∧ ∃ q : ℕ → V, (∀ i, |p - q i| ≤ ((i:ℝ)+1)⁻¹ • ρ) ∧
    (∀ i, ∃ t, wT t = wP (q i)) ∧ Tendsto (fun i => wP (q i)) atTop (𝓝 (wP p))

/-- Inputs to column detection. -/
structure Alibi : Prop where
  fill (p) : ∃ t, ∃ d : VAt U.ds Y, U.red.Presented t p d
  attain (t p) : wT t = wP p → ∃ d, U.ext.Global (U.coupling h (t,p)) d ∧
    U.ext.Presented ((U.family.pattern h t).app Y) p (d.app Y)
  tune : Tunable wT wP


/-- Output of detector. -/
structure Detective : Prop where
  forms : Function.Injective (U.family.atO h Y)
  patterns : Function.Injective (U.family.pattern h)
  detect (wP : V →ₗ[ℝ] W) : U.Alibi Y h wT wP → U.Detected h wT wP

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
