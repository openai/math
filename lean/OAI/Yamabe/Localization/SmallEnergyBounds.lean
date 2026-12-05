module
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-!
Pointwise spinor bounds and integral bounds on the spinor and both curvature components.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Localization.Seam
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E

/--
Pointwise spin bound and bounds on three nonnegative energies (on compact subsets).
Ambient curvature (not within-set). Used assuming regularity and bundle goodness.
-/
structure SmallEnergyOn (q : Equation X) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (L ε : ℝ) (s : Set X) : Prop where
  spin (x) : x ∈ s → ‖z.v x‖ ≤ L
  spin_int (K : Set X) : IsCompact K → K ⊆ s →
    (∫ x in K, ‖z.v x‖ ^ 4 ∂q.metric.volumeMeasure) ≤ ε
  sd_int (K : Set X) : IsCompact K → K ⊆ s →
    (∫ x in K, ‖q.Fplus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ ε
  asd_int (K : Set X) : IsCompact K → K ⊆ s →
    (∫ x in K, ‖q.Fminus B z.A x‖ ^ 2 ∂q.metric.volumeMeasure) ≤ ε

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X} {L ε L' ε' : ℝ} {s t : Set X}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem SmallEnergyOn.mono (h : SmallEnergyOn q B z L ε s)
    (l : L ≤ L') (e : ε ≤ ε') (sub : t ⊆ s) : SmallEnergyOn q B z L' ε' t :=
  { spin := fun _x hx => (h.spin _ (sub hx)).trans l
    spin_int := fun _ c k => (h.spin_int _ c (Subset.trans k sub)).trans e
    sd_int := fun _ c k => (h.sd_int _ c (Subset.trans k sub)).trans e
    asd_int := fun _ c k => (h.asd_int _ c (Subset.trans k sub)).trans e }

end Yamabe.Localization.Seam

end

end OAI
