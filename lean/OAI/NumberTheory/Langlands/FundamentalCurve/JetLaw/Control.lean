module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Local
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Local control of jet-law expressions (statements)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections TimeGroup _root_.MeasureTheory

variable {R : Arith} {A : R.Bundle} {P : PrimePlaces R}

namespace Probe

/-- Local discrepancy allowance at depth b between two probes. -/
inductive Near (b d : ℝ) : Probe A → Probe A → Prop
  | cuts {X Y} : (∀ n, b * dist (X n) (Y n) ≤ d) → Near b d (cut X) (cut Y)
  | marks {x y} : |x - y| * A.rank ≤ d → Near b d (mark x) (mark y)
  | arbitrary {X Y} : b * A.rank ≤ d → Near b d X Y

variable {Z : Type*} [TopologicalSpace Z]

/-- A continuously varying probe. -/
inductive ContinuousFamily : (Z → Probe A) → Prop
  | cuts {X : Z → ℝ → A.Cut} : Equicontinuous (fun n z => X z n) →
      ContinuousFamily (fun z => cut (X z))
  | marks {x} : Continuous x → ContinuousFamily (fun z => mark (x z))

/-- A probe with regularity sufficient for measurability of colengths. -/
inductive Regular [MeasurableSpace Z] : (Z → Probe A) → Prop
  | cuts {X : Z → ℝ → A.Cut} : Equicontinuous (fun n z => X z n) →
      Regular (fun z => cut (X z))
  | marks {x} : Measurable x → Regular (fun z => mark (x z))

end Probe

/-- Sufficient Lipschitz estimates for continuity and integration arguments.
Cost counts all leaf occurrences. -/
structure Control (γ : ReturnGerm P) (A : R.Bundle) : Prop where
  upper {b} (hb : 0 ≤ b) {ι : Type} (e : LatExpr ι) (X : ι → Probe A) :
    colen γ b e X ≤ b * A.rank
  compare {b c} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {ι : Type} (e : LatExpr ι) {X Y : ι → Probe A}
    (d : ι → ℝ) (hd : ∀ i, Probe.Near b (d i) (X i) (Y i)) :
    |colen γ b e X - colen γ c e Y| ≤
      e.cost (fun i => |b - c| * A.rank + d i)

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Integrated discrepancy allowance, with an integrable majorant. -/
def Close (f : Profile G) (d : ℝ) (X Y : TimeGroup G → Probe A) : Prop :=
  ∃ u : TimeGroup G → ℝ, Integrable u (kappa G) ∧ (∫ z, u z ∂kappa G) ≤ d ∧
    ∀ z, Probe.Near (f z * scale z) (u z * scale z) (X z) (Y z)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
