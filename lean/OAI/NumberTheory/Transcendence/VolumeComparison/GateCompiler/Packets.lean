module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.CommonInputs
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GateCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails

/-!
# Parcels

Common-input approximation specifications for *Arithmetic estimates* §13.1.
This is for *arithmetic* seeds: gate primitives are actual
prescriptions (`Fleet`). Outputs are sailcloths:
the leaves too are actual arithmetic prescriptions
(unlike the script syntax of a `Maker` receipt).

`PairApproximator` is what can be obtained at fixed input budget and
precision; in particular, three integers M, w, D that work uniformly,
and the ability to handle pairs: one cable, one common enlargement,
two sailcloths, each with its guarantees. The guarantees cover:

* the baseline (stage bounds, pulse)
* guarding, size, shifts
* action of gates and satisfaction of hypotheses (every place at
  which the corresponding input hypotheses are given)
* accuracy and tails at the signal scale
* continuity transfer from script actions (explicit distance
  comparison; in particular can use for varying phase sequences).

See also `Maker`, `Spot`; credits there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice PeriodBounds Puiseux Filter
attribute [local instance] clipTail

variable {ι J K : Type} [Fintype J] [Field K] {X Z : Reg ι}

namespace EvaluationScale

/-- A cloud of ports for measuring approximation of x.
Gate costs and determinant on the ultrafilter. -/
structure AdmissibleEvaluation [OperatorBounds] (d : EvaluationScale ι) (n : ℕ) (x : Seed (Fleet J K) X)
    (C : PriceSystem ι) (p : ι → Port J K C.fire) : Prop where
  trial : d.Trial C
  east : ∀ i, C.side i = .east
  spot : ∀ᶠ i in C.U, x.All fun _ g => (p i).Spot (C.t i) (n * d.R) (g i)

/-- Certificate for seed x approximated on cable b by sailcloth s.
Input budget n and precision ε (units of d.R).
Output w: clip width; M: size and baseline stage budget;
D: for rapid tails. -/
structure ApproximationWitness (d : EvaluationScale ι) (n M w D : ℕ) (ε : ℝ) (x : Seed (Fleet J K) X)
    (b : Cable (X.prod Z)) (s : ScoredGateTerm J K (X.prod Z)) : Prop where
  aux : DivPow Z X
  stage : d.Stage M b
  size : s.size = M
  marks : s.Marks (M * d.R)
  guard : s.Sealed ((fun _ => 1), 0) (w * d.R)
  reads :
    s.All fun a _ => ∃ r : Script (Fleet J K) (X.prod Z),
      r.fleet = a.1 ∧ r.gates ⊆ x.gates ∧ r.depth ≤ M ∧
      ∀ [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p),
        d.AdmissibleEvaluation n x C p → ∀ y,
        (pilot C.mood p _ a.1).act C y = r.play C (pilot C.mood p) y
  wire_gates : x.gates = [] →
    s.All fun a _ => ∀ i, ∃ e, a.1 i = glPerm _ e
  carries [NumberField K] (i) {e : J → ℕ+} (T : GrowthBudget K e) :
    (x.All fun _ g => T.Carries (g i)) →
    s.All fun a _ => (T.dilate (2^M)).Carries (a.1 i)
  spot (i) {f : ValuationType} [CompleteSpace f.Top] (q : Port J K f) (t c : ℝ) :
    0 < t → 0 ≤ c → (x.All fun _ g => q.Spot t c (g i)) →
    s.All fun a _ => q.Spot t (2^M * c) (a.1 i)

  pulse [OperatorBounds] (C : PriceSystem ι) (h : d.Trial C) :
    (stage.pulse C.mood h.step).scroll.lat C = (b.eval C).val
  rapid [OperatorBounds] (C : PriceSystem ι) (h : d.Trial C) :
    Rapid (hallO C _) (b.eval C) (D * d.R) 0
  /-- Actions at sailcloth leaves are truly given by the arithmetic
  matrices (eventually at ports; indeed trace at every qualified index). -/
  traces [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p) :
    d.AdmissibleEvaluation n x C p →
    s.All fun a _ =>
      (∀ᶠ i in C.U, (p i).Spot (C.t i) (2^M * (n * d.R)) (a.1 i)) ∧
      ∀ i, (p i).Qualified (a.1 i) →
        (p i).Traces (a.1 i) (hereGL (pilot C.mood p _ a.1) i)
  endpoints [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p) :
    d.AdmissibleEvaluation n x C p →
    s.All fun a _ => Rapid (b.eval C) (ScoredGateTerm.start C p b a.1) (D * d.R) 0
  strip [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p) :
    d.AdmissibleEvaluation n x C p → Strip (b.eval C) (s.sem C p b) (w * d.R)
  cost [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p) :
    d.AdmissibleEvaluation n x C p →
    dist (s.sem C p b) (x.eval C (pilot C.mood p) ⊠ hallO C (Z.safe C.mood)) ≤ ε * d.R
  compare [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top] (p q) (c : ℝ) :
    d.AdmissibleEvaluation n x C p → d.AdmissibleEvaluation n x C q →
    (∀ r : Script (Fleet J K) (X.prod Z), r.gates ⊆ x.gates → r.depth ≤ M →
      dist (endpoint C (pilot C.mood p) b r) (endpoint C (pilot C.mood q) b r) ≤ c) →
    dist (s.sem C p b) (s.sem C q b) ≤ M * c

end EvaluationScale

structure PairApproximator (n : ℕ) (ε : ℝ) where
  M : ℕ
  w : ℕ
  D : ℕ
  w_pos : 0 < w
  w_le : w ≤ M
  send {ι J K : Type} [Fintype J] [Field K] {X : Reg ι}
    (d : EvaluationScale ι) (x : Bool → Seed (Fleet J K) X) (h : ∀ u, d.InputBounds n (x u)) :
    ∃ (Z : Reg ι) (b : Cable (X.prod Z)), ∀ u, ∃ s, d.ApproximationWitness n M w D ε (x u) b s

class PairApproximation : Prop where
  ready (n : ℕ) (ε : ℝ) (he : 0 < ε) : Nonempty (PairApproximator n ε)

theorem PairApproximator.available [PairApproximation] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (PairApproximator n ε) := PairApproximation.ready n _ he

end OAI.NumberTheory.Transcendence.VolumeComparison
