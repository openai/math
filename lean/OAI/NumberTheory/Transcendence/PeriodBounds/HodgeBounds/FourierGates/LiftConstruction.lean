module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GatePair
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Packets

/-!
# Making a rig

Section 13.1 to 13.2 at our job format. Includes the `ApproximationWitness`
guarantees, plus a few consequences for the jobs API.
Input: jobs at budget N, error ε (in signal units), k ≥ 2.
Output resources M, w, D as for Parcels, with the same meanings:
M also bounds rig syntax; w times signal is the envelope.
Uniformly. At any such job one gets a rig; all phase
and evaluation guarantees are requested after the prescription of the rig.

Credits as in `ApproximationWitness`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Filter VolumeComparison Puiseux

/-- Fixed scale parameters for arithmetic approximations at job format.
L controls shape constraints (power alphabet), not the budget. -/
abbrev stage {k : ℝ} (hk : 2 ≤ k) (n L : ℕ) : EvaluationScale ℕ :=
  ⟨k, signal k n, (by norm_num : (0:ℝ) < 2).trans_le hk,
    signal_pos ((by norm_num : (1:ℝ) < 2).trans_le hk) n, L, tick, atTop⟩

/-- Room for East measurement. -/
structure Pod.Check [OperatorBounds] (F : Pod ℕ) : Prop where
  t : F.b.t = tick
  step : F.b.step = tick
  free : (F.b.U : Filter ℕ) ≤ atTop
  east : ∀ i, F.s i = .east
  flagTemplateLaws : FlagTests.FlagTemplateLaws F.C

lemma Pod.Check.trial [OperatorBounds] {F : Pod ℕ} (h : F.Check) {k : ℝ} (hk : 2 ≤ k)
    {n L : ℕ} (hL : 1 < L) :
    (stage hk n L).Trial F.C :=
  ⟨h.flagTemplateLaws, Nat.zero_lt_one.trans hL, h.step, h.free⟩

variable {K : Type} [Field K]

namespace Job

section
variable [OperatorBounds]

abbrev faceA (j : Job K) (F : Pod ℕ) (σ : K →+* ℂ) (t : ℕ → Spin) : Hall F.C (F.safe j.X) :=
  j.A.eval F.C (j.play F.b σ t)

abbrev faceD (j : Job K) (F : Pod ℕ) (σ : K →+* ℂ) (t : ℕ → Spin) : Hall F.C (F.safe j.X) :=
  j.D.eval F.C (j.play F.b σ t)

end

structure Capsule (j : Job K) {k : ℝ} (hk : 2 ≤ k) (n L N M w D : ℕ) (ε : ℝ)
    {Z : Reg ℕ} (r : Rig K (j.X.prod Z)) : Prop where
  powered : 1 < L
  approxInput : (stage hk n L).ApproximationWitness N M w D ε j.A r.G r.A
  approxReference : (stage hk n L).ApproximationWitness N M w D ε j.D r.G r.D
  width : r.L = w * signal k n
  form : r.Form (stage hk n L) M
  carries [NumberField K] (i : ℕ) (s : GrowthBudget K j.e) :
    j.Carries i s → r.Gates fun g => (s.dilate (2^M)).Carries (g i)
  spot (i : ℕ) (p : Port Bool K .arch) (t c : ℝ) :
    0 < t → 0 ≤ c →
    (j.Both fun _ g => p.Spot t c (g i)) →
    r.Gates fun g => p.Spot t (2^M * c) (g i)
  outings [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) (t : ℕ → Spin) :
    F.Check → j.View k n N F σ →
    (stage hk n L).AdmissibleEvaluation N j.A F.C (Rig.ports j.toPrescribedBranch σ t) ∧
    (stage hk n L).AdmissibleEvaluation N j.D F.C (Rig.ports j.toPrescribedBranch σ t)
  focus [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) :
    F.Check → j.View k n N F σ →
    r.Focus j.toPrescribedBranch F σ (2^M * (N * signal k n))
  cost [OperatorBounds] (F : Pod ℕ) (σ : K →+* ℂ) (t : ℕ → Spin) :
    F.Check → j.View k n N F σ →
    let o := hallO F.C (F.safe Z)
    dist (r.value j.toPrescribedBranch F σ r.A t) (j.faceA F σ t ⊠ o) ≤ ε * signal k n ∧
    dist (r.value j.toPrescribedBranch F σ r.D t) (j.faceD F σ t ⊠ o) ≤ ε * signal k n

end Job

def UniformLiftBound (N : ℕ) (ε : ℝ) (M w D : ℕ) :=
  0 < w ∧ w ≤ M ∧ ∀ {K : Type} [Field K] (j : Job K) {k : ℝ} (hk : 2 ≤ k) (n : ℕ),
    j.Form k n N → ∃ (L : ℕ) (Z : Reg ℕ) (r : Rig K (j.X.prod Z)),
      j.Capsule hk n L N M w D ε r

class LiftConstruction : Prop where
  make (N : ℕ) (ε : ℝ) : 0 < ε → ∃ M w D, UniformLiftBound N ε M w D

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
