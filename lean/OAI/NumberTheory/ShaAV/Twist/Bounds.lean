module

public import OAI.NumberTheory.ShaAV.Twist.Grid
public import OAI.NumberTheory.ShaAV.Twist.Splitting
public import OAI.NumberTheory.ShaAV.Metric.Group
import OAI.NumberTheory.ShaAV.Metric.Inertia
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Quantitative splitting on a standard abelian variety

Verify the inertia criterion at primes with no slack in the metric estimates:
inertia acts trivially modulo reduction, and multiplication by a unit separates
points with the same reduction.

This yields low-cost fields for splitting twists, as well as (via
`AV.exists_division_field` and `AV.exists_grid_field`) precise control of the
local different when adjoining division or torsion points.
-/

public section
noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module Real Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable [MetricKit] (X : AV) [X.Standard] {F : Amb} [NumberField F] (d : X.Defined F)

namespace AV

attribute [local instance] pads

lemma inertiaGood {p : Nat.Primes} (good : ∀ e : Pad p, X.slack (.fin e) = 1) :
    (X.auto d).InertiaGood p := by
  have := d.algebraic
  intro m prime e x hx g hg he
  have ge : F ≤ padAlg e := (le_alg F).trans (alg_le_padAlg _)
  have hrat := (X.auto_defined_of_le d ge).mp hx
  rw [smul_sub, sub_eq_zero] at he
  exact X.eq_of_nsmul_eq (good e) ((World.v_nat_unit e m).mpr prime) he
    (hrat.chord_inertia (d g.property).toStable hg)

lemma cofinite_inertiaGood : ∀ᶠ p in cofinite, (X.auto d).InertiaGood p :=
  X.slack.cofinite.mono fun _ good => X.inertiaGood d good

lemma cheapSplit [TorusKit] : (X.auto d).CheapSplit :=
  GAction.cheapSplit (X.auto_regular d) _ X.torsion_ncard (X.cofinite_inertiaGood d)

end AV

/-- A field defining the twisted zero, with bounds uniform in the twist and multiplier. -/
theorem Twist.split [TorusKit] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ T : Twist (X.auto d), T.Killed m →
      ∃ (K : Amb) (_ : NumberField K), F ≤ K ∧ T.Defined K 0 ∧
        log (finrank ℚ K) ≤ C * (1 + log m) ∧ adelicCost K ≤ C * (1 + log m)^2 :=
  X.cheapSplit d

end SAV
