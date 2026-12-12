module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GatePair

/-!
# Fourier realization of amplified expressions

*Arithmetic estimates* §13.2, §13.3: constructs the two expressions for the
volumes, and proves what each summand means. The row volume computation
on this syntax (including the final projections) is separate.
`Rig.Combinatorics` proves the arithmetic features (including the
effect of branch changes). `Rig.Scene` certifies interpretation via
`Optics`.

Here statements are given for one schedule with window count fixed
throughout the cloud index. Tests can thus be specified with variable
counts by at each index using specifications at fixed count
(c.f. `Calendar`); for interpretation use the count holding on the
ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison Filter Topology

variable {ι K : Type} [Field K] {X : Reg ι}

open Batch ShiftedLattice Circuit Puiseux Pump

namespace Rig

variable (r : Rig K X) (a : PrescribedBranch K) (w : Board ι) (ha : FourierAmplification)

/-! ### Arithmetic -/

def fork (i : ι) (π : Equiv.Perm (Fin a.d)) :
    Equiv.Perm (a.hub w X i) :=
  branch π

abbrev Scope (K : Type) [Field K] := Port Bool K .arch

/-- Wherever both evaluations converge (in both directions), the
base arguments agree and the embeddings agree on the original
forward leaf coefficients. -/
structure Over (i : ι) (p q : Scope K) : Prop where
  root : ∀ j, p.z j ^ (a.e j : ℕ) = q.z j ^ (a.e j : ℕ)
  left : r.Gates fun g => p.Qualified (g i)
  right : r.Gates fun g => q.Qualified (g i)
  agree : r.Gates fun g => ∀ d,
    (coeffM (g i).val d).map p.σ = (coeffM (g i).val d).map q.σ

/-- Amplified arithmetic expressions and masks compatible with this
one permutation acting on the d index. -/
structure Via (i : ι) (p q : Scope K) (π : Equiv.Perm (Fin a.d)) : Prop where
  change (v) : (r.wye a w ha v).Gates fun g =>
    p.Qualified (g i) ∧ q.Qualified (g i) ∧
    p.evalM (g i).val = (q.evalM (g i).val).submatrix (fork a w i π) (fork a w i π)
  filter (v) : (r.wye a w ha v).Filters fun s =>
    ∀ x, x ∈ s i ↔ fork a w i π x ∈ s i
  acts (step) :
    let M := (r.cable a w).modem step i
    M.net.Local M.net (fork a w i π)

structure Fit (d : EvaluationScale ι) (M : ℕ) : Prop where
  stage : d.Stage (M+4) (r.cable a w)
  size v : (r.wye a w ha v).size ≤ 2*M+1
  marks v : (r.wye a w ha v).Marks (M * d.R + |v.getD 0|)
  guardA : (inflate a w ha r.A).Sealed (1,0) r.L
  guardD : (inflate a w ha r.D).Sealed (1,0) r.L

structure Combinatorics : Prop where
  fit {d M} :
    r.Form d M → d.crew 1 w.all → d.crew 1 a.array → r.Fit a w ha d M
  carries [NumberField K] {i s} :
    (r.Gates fun g => GrowthBudget.Carries (s : GrowthBudget K a.e) (g i)) →
      ∀ v, (r.wye a w ha v).Gates fun g => s.Carries (g i)
  safe {i σ t c} :
    (r.Gates fun g => a.Sturdy σ t c (g i)) →
      ∀ v, (r.wye a w ha v).Gates fun g => a.Sturdy σ t c (g i)
  spot {i t c} (p : Scope K) :
    (r.Gates fun g => p.Qualified (g i) ∧
      ∀ l : Fin (w.N i), ∀ j : Fin a.d,
        (Port.mk p.σ (Pump.read (p.σ a.ζ) p.z l j) : Scope K).Spot t c (g i)) →
      ∀ v, (r.wye a w ha v).Gates fun g => p.Spot t c (g i)
  perm {i p q} : r.Over a i p q → ∃ π, r.Via a w ha i p q π

/-! ### Interpretation -/

variable [OperatorBounds] (F : Pod ι) (σ : K →+* ℂ)

/-- Interpretation for a single sheet, also applicable to every
intermediate summand. -/
structure Slide (p : ScoredGateTerm Bool K X) : Prop where
  fluid : Fluid F.b.U (r.value a F σ p)
  samples {θ t} : Tendsto t F.b.U (𝓝 θ) →
    a.FourierArray F w (a.omega σ) θ (fun s => r.value a F σ p (fun _ => s))
      (r.pumped a w ha F σ p t)

structure Scene : Prop where
  baseline : (r.cable a w).eval F.C = a.repeatHub F w (r.G.eval F.C)
  ceiling (t) :
    r.pumped a w ha F σ r.ceiling t =
      shift (a.repeatHub F w (r.G.eval F.C)) r.L
  fluid : Fluid F.b.U (r.value a F σ r.A)
  still : Still (r.value a F σ r.D)
  stripA (t) : Strip (r.value a F σ r.A t) (r.G.eval F.C) r.L
  stripD (t) : Strip (r.value a F σ r.D t) (r.G.eval F.C) r.L
  report (θ) :
    (r.optic a w ha F σ θ).Report (a.omega σ) θ (r.curve a F σ)
  evalA {θ t} :
    Tendsto t F.b.U (𝓝 θ) →
    r.pumped a w ha F σ r.A t = (r.optic a w ha F σ θ).A
  evalD (θ t) :
    r.pumped a w ha F σ r.D t = (r.optic a w ha F σ θ).D₀

end Rig

/-- The deterministic amplification step. -/
class Zoom : Prop where
  arithmetic {ι K : Type} [Field K] {X : Reg ι}
      (r : Rig K X) (a : PrescribedBranch K) (w : Board ι) (ha : FourierAmplification) :
    r.Combinatorics a w ha
  summand {ι K : Type} [Field K] [OperatorBounds] {X : Reg ι}
      (r : Rig K X) (a : PrescribedBranch K) (w : Board ι) (ha : FourierAmplification)
      (F : Pod ι) (σ : K →+* ℂ) (p : ScoredGateTerm Bool K X) {c : ℝ} :
    (∀ᶠ i in F.b.U, Rig.gates p fun g => a.Sturdy σ (F.b.t i) c (g i)) →
    (Rig.gates p fun g => ∀ z, Fluid F.b.U (a.actionAt F σ g z)) →
      r.Slide a w ha F σ p
  scene {ι K : Type} [Field K] [OperatorBounds] {X : Reg ι}
      (r : Rig K X) (a : PrescribedBranch K) (w : Board ι) (ha : FourierAmplification)
      (F : Pod ι) (σ : K →+* ℂ) {c : ℝ} :
    Cheap F.W.toPace w.all → Cheap F.W.toPace a.array →
    r.Guard → r.Focus a F σ c →
      r.Scene a w ha F σ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
