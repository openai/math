module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Continuation.ProbeSource
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Continuation.ChargeRepresentatives
public import OAI.Yamabe.Clutching.ChargeLattice

/-!
Compactification data for the perturbed equations over a family of charge representatives.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.PerturbedEquations
open Filter Topology Manifolds Sobolev Gauge Monopole RoundSphere Clutching ResolventProbe

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

section
variable {L : Type} [Fintype L]
  {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
  {m : ℕ} [HighOrder m]

/-- Sobolev residual after forcing. Intended with bundles and equation data
smooth, `B.rotationBundle = P`, and the Sobolev order `m` is high. -/
def forced (g : L → Source P) (q : Equation X) (w : L → ℝ)
    (x : ConfigurationSpace B (m + 1)) : OutputSpace B m :=
  monopoleMap B q m x + ∑ i, w i • (g i).configurationOperator q B m x

/-- The orbit has a solution representative. -/
def SolvesPerturbedEquation (g : L → Source P) (q : Equation X) (w : L → ℝ)
    (z : (configurationAction B (m + 1)).OrbitSpace) : Prop :=
  ∃ x, (configurationAction B (m + 1)).orbitProjection x = z ∧ forced g q w x = 0

end

local notation "K" => Fin 3 → ℤ

/-- Sobolev configuration quotient on the canonical bundle of charge `k`.
Orders: `m + 1` for configurations, `m + 2` for gauge transformations. -/
abbrev Orbit (r : ChargeRepresentatives P) (m : ℕ) [HighOrder m] (k : K) : Type :=
  (configurationAction (r.representative k) (m + 1)).OrbitSpace

/-- Weak observations with separation and compactness properties. -/
structure Compactification (r : ChargeRepresentatives P) (q : ℝ → Equation X) (m : ℕ)
    [HighOrder m] where
  /-- Observations across charges, independent of stabilization. -/
  obs (k : K) : Orbit r m k → ℕ → ℝ
  /-- Continuous on each quotient. -/
  continuous_obs (k : K) : Continuous (obs k)

  /-- Distinguishes solutions across charges (same stabilization, same parameters). -/
  eq_charge {L : Type} [Fintype L] {g : L → Source P} {t : ℝ} {w : L → ℝ}
      {k k' : K} {z : Orbit r m k} {z' : Orbit r m k'} :
    SolvesPerturbedEquation g (q t) w z → SolvesPerturbedEquation g (q t) w z' →
    obs k z = obs k' z' → k = k'
  /-- Likewise for solutions at the same charge. -/
  eq_sol {L : Type} [Fintype L] {g : L → Source P} {t : ℝ} {w : L → ℝ}
      {k : K} {z z' : Orbit r m k} :
    SolvesPerturbedEquation g (q t) w z → SolvesPerturbedEquation g (q t) w z' →
    obs k z = obs k z' → z = z'

  /-- For solutions with convergent parameters the charges (≤ target) are
  eventually constant along the ultrafilter. -/
  charges {L : Type} [Fintype L] {g : L → Source P}
      {I : Type} (l : Ultrafilter I)
      {t : I → ℝ} {w : I → L → ℝ} {t₀ : ℝ} {w₀ : L → ℝ}
      {k : I → K} {z : (i : I) → Orbit r m (k i)} :
    Tendsto t l (𝓝 t₀) → Tendsto w l (𝓝 w₀) →
    (∀ i, k i ≤ targetCharges) →
    (∀ i, SolvesPerturbedEquation g (q (t i)) (w i) (z i)) →
    ∃ k₁, ∀ᶠ i in l, k i = k₁

  /-- Strong convergence within a charge, or a strict charge drop with weak
  convergence (meaning: observations converge). -/
  converges {L : Type} [Fintype L] {g : L → Source P}
      {I : Type} (l : Ultrafilter I)
      {t : I → ℝ} {w : I → L → ℝ} {t₀ : ℝ} {w₀ : L → ℝ}
      {k : K} {z : I → Orbit r m k} :
    Tendsto t l (𝓝 t₀) → Tendsto w l (𝓝 w₀) →
    k ≤ targetCharges →
    (∀ᶠ i in l, SolvesPerturbedEquation g (q (t i)) (w i) (z i)) →
    (∃ z₀ : Orbit r m k, SolvesPerturbedEquation g (q t₀) w₀ z₀ ∧ Tendsto z l (𝓝 z₀)) ∨
    (∃ k₀ < k, ∃ z₀ : Orbit r m k₀,
      SolvesPerturbedEquation g (q t₀) w₀ z₀ ∧ Tendsto (obs k ∘ z) l (𝓝 (obs k₀ z₀)))

  /-- For solutions at charge ≤ target, the trilinear spinor isn't identically zero. -/
  mem_trilinearLocus {L : Type} [Fintype L] {g : L → Source P} {t : ℝ} {w : L → ℝ}
      {k : K} {x : ConfigurationSpace (r.representative k) (m + 1)} :
    k ≤ targetCharges → forced g (q t) w x = 0 → x ∈ trilinearLocus (r.representative k) (m + 1)

end Yamabe.Continuation.PerturbedEquations

end

end

end OAI
