module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.GatePair
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowSchedule
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TagCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes

/-!
# Repetition tag costs

*Arithmetic estimates* §13, amplification. One finite-cloud index.

Recall: in the two presentations of the optical identity, variables
are copies of the amplified baseline. One per column. That baseline
itself represents one copy of the original baseline per sample,
per branch. Changing this repetition bookkeeping has a cost. The
statement here covers any bounded number of columns, and is uniform
in *any* row readout (in particular the rows with transformed gates).
It compares arbitrary tags on the wide variables with arbitrary tags
on the original variables. We give availability at regular radii,
and cover arbitrary choices at those radius bounds.

A column is a variable (*not* one of the many Fourier coefficients).
The amplification adds two axes, both at the wire origin.
Splitting up a column requires no action on the row coefficients,
just a change of labels. No operation is prescribed here on
*generators* already involving transformed gates. The cost compares
each row system on the variables.

Builds on TensorArrays (`Slate`, `Quotation`, also `Patterns` for ideas),
 In particular the quantitative tag
change is just the panel bound in `Quotation`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation VolumeComparison TensorArrays Matrix Filter Topology

namespace Rig

variable {K : Type} [Field K] {X : Reg ℕ}
  (r : Rig K X) (a : PrescribedBranch K) (w : Board ℕ) (i : ℕ)
  (E : Type) [Fintype E]

/-- One amplified baseline variable per occurrence. -/
@[implicit_reducible]
def columns : Clay where
  I := E
  V _ := a.hub w X i
  g _ := Gen.pulse ((r.cable a w).layout tick i)

/-- Equivalent host space, unamplified variables. -/
@[implicit_reducible]
def narrow : Clay where
  I := E × Fin (w.N i) × Fin a.d
  V _ := X i
  g _ := Gen.pulse (r.G.layout tick i)

def joinE : (r.narrow a w i E).Var ≃ (r.columns a w i E).Var where
  toFun
  | ⟨(e,l,j),x⟩ => ⟨e,l,j,x⟩
  invFun
  | ⟨e,l,j,x⟩ => ⟨(e,l,j),x⟩

/-- Cost-of-change estimate when the repetition has size at least two.
`P` bounds both the column count and the temperature budget. -/
def fee (k P : ℝ) :=
  (4 * (2 * P + 1) * (P+1)) * k * tick i * Real.logb 2 (a.d * (w.N i : ℝ))

structure Tagged (k : ℝ) (P : ℕ) : Prop where
  sitesNarrow : (r.narrow a w i E).std.portLayout.rad ≤ tick i * (P * k)
  sitesColumns : (r.columns a w i E).std.portLayout.rad ≤ tick i * (P * k)
  cost (ol : Wheel) (s : (r.columns a w i E).Ink) (t : (r.narrow a w i E).Ink)
      {Y : Type} [Fintype Y] [Nonempty Y] (A : Matrix Y (r.columns a w i E).Var ℂ)
      (ha : Surj A) :
    2 ≤ a.d * w.N i →
    ol.t = tick i →
    s.portLayout.rad ≤ tick i * (P * k) →
    t.portLayout.rad ≤ tick i * (P * k) →
    |ol.vol ((r.columns a w i E).panel s A ha) -
      ol.vol ((r.narrow a w i E).panel t (A.submatrix id (r.joinE a w i E))
        (Clay.surj_recols ha _))| ≤ fee a w i k P
  unfold_tags (s : (r.columns a w i E).Ink) :
    ∃ t : (r.narrow a w i E).Ink, t.portLayout = s.portLayout ∧
    ∀ {Y : Type} (A : Matrix Y (r.columns a w i E).Var ℂ) (ha : Surj A),
      (r.narrow a w i E).panel t (A.submatrix id (r.joinE a w i E)) (Clay.surj_recols ha _) =
        (r.columns a w i E).panel s A ha

end Rig

/-- Finite row volume cost and asymptotics (given for each fixed window
count; schedules switching among finitely many such boards need
just the elementary finite conjunction). -/
structure TagPrices : Prop where
  estimate {K : Type} [Field K] {X : Reg ℕ}
      (r : Rig K X) (a : PrescribedBranch K) (w : Board ℕ) (i : ℕ)
      (E : Type) [Fintype E] [Nonempty E] {k : ℝ} {P L : ℕ} :
    1 ≤ k → Fintype.card E ≤ P → r.G.Format L (P * k) →
      r.Tagged a w i E k P
  small {K : Type} [Field K] (a : PrescribedBranch K) (w : Board ℕ) (k P : ℝ) :
    w.Speed → Tendsto (fun i => Rig.fee a w i k P) atTop (𝓝 0)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
