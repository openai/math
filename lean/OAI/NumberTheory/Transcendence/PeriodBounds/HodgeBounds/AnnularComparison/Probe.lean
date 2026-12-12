module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Polish
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions

/-!
# Tangent distance and robustness — experiment interface

*Arithmetic estimates* Appendix H. Syntax/claims only. For clients using the
experiment comparisons in calibration and annular arguments.
Background on tangent cone (especially the statement here on distance limits)
is standard; see also Planet.Tangent (from OpenAI Geometry — see
credits there) for backing at the level of the whole cone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Filter Topology Equiv
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

universe u

section Tangent

open scoped unitInterval

/-- Distance of the logs at o. -/
def tangent {X : Type u} [MetricSpace X] [Space X] (o x y : X) : ℝ :=
  limUnder (𝓝[>] (0 : I)) fun t => dist (chord o x t) (chord o y t) / (t : ℝ)

/-- *Arithmetic estimates* tangent distance convention. -/
def TangentBasics : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Space X] (o x y : X),
    Tendsto (fun t : I => dist (chord o x t) (chord o y t) / (t : ℝ)) (𝓝[>] 0)
        (𝓝 (tangent o x y)) ∧
    tangent o x y ∈ Set.Icc 0 (dist x y) ∧
    (∀ t : I, (t : ℝ) * tangent o x y ≤ dist (chord o x t) (chord o y t))

end Tangent

namespace Rect

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {M E S : Safe C.mood}

/-- Tangent version of `shift`. **Always at Q**, whatever the baseline.
The ideal action is specified here as a permutation of labels. -/
def tanShift (p : ∀ i, Perm (ax M E S i)) (bm : Hall C M) (x : Hall C E)
    (s : Hall C S) : ℝ :=
  tangent (hallO C (ax M E S)) (operand bm x s) (run (AdmissibleGate.perm p) (operand bm x s))

/-- Tangent version of `distance`. **Always at Q**.
The same operator acts with copy one or two according to the side. -/
def tanDistance (p : ∀ i, Perm (ax M E S i)) (g : ∀ i, Perm (M i))
    (bm : Hall C M) (x xh xj : Hall C E) (s : Hall C S) : ℝ :=
  tangent (hallO C (page M E S))
    (output (.perm p) g bm x xh xj s false)
    (output (.perm p) g bm x xh xj s true)

end Rect

open Rect Matrix

/-- Client API for robustness, tangent lower bounds in the two experiments. -/
class Guarded : Prop extends OperatorBounds where
  hatch {F : ThermalInput} {X : Safe F.C.mood} {u : ∀ i, GL (X i) ℂ}
    {p : ∀ i, Perm (X i)} (h : Accurate F X (fun i => (u i).val) p) :
    ∃ g : X ⇝ X, ∀ i, g.mat i = (u i).val
  shift_le {F : ThermalInput} {M E S : Safe F.C.mood}
    {u : ax M E S ⇝ ax M E S} {p : ∀ i, Perm (ax M E S i)}
    (h : Accurate F (ax M E S) u.mat p)
    (bm : Hall F.C M) (x : Hall F.C E) (s : Hall F.C S) :
    tanShift p bm x s ≤ Rect.shift u bm x s
  distance_le {F : ThermalInput} {M E S : Safe F.C.mood}
    {u : ax M E S ⇝ ax M E S} {p : ∀ i, Perm (ax M E S i)}
    (h : Accurate F (ax M E S) u.mat p) (g : ∀ i, Perm (M i))
    (bm : Hall F.C M) (x xh xj : Hall F.C E) (s : Hall F.C S) :
    tanDistance p g bm x xh xj s ≤ distance u g bm x xh xj s

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
