module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Data.EReal.Operations

/-!
# Supermodular degrees

Common setup for "Slopes and changes of degree" in Paper 1 and
"Projection of flags under arithmetic extension" in Paper 5.

* `Degree L` is an upper-semicontinuous supermodular function (of the
  cuts in the ranked lattice `L`), bounded above and allowed to take `-∞`.
  It is zero on bottom and finite on top.
  We use the total units of Paper 1 throughout, not normalizing the rank.
* `D.profit t`: the best degree net of an amount `t` per unit of rank.
  This is `H_D` of Paper 1.

The slope theory uses `CutOK` on `L`, but for the definitions we don't
require completeness or rank normalization yet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- The supermodular inequality on a lattice. -/
def Supermodular {α : Type*} [Lattice α] {β : Type*} [Add β] [LE β]
    (f : α → β) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)

/-- A supermodular degree. -/
structure Degree (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] where
  toFun : L → EReal
  bot : toFun ⊥ = 0
  top_ne_bot : toFun ⊤ ≠ ⊥
  bounded : ∃ C : ℝ, ∀ x, toFun x ≤ C
  supermod : Supermodular toFun
  usc : letI := Ranked.metricSpace L; UpperSemicontinuous toFun

namespace Degree

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

instance : CoeFun (Degree L) (fun _ => L → EReal) := ⟨toFun⟩

@[ext]
theorem ext {D E : Degree L} (h : ∀ x, D x = E x) : D = E := by
  cases D
  cases E
  cases funext h
  rfl

variable (D : Degree L)

attribute [simp] bot top_ne_bot

@[simp]
theorem ne_top (x : L) : D x ≠ ⊤ := by
  obtain ⟨c, hc⟩ := D.bounded
  exact ((hc x).trans_lt (EReal.coe_lt_top _)).ne

theorem upperSemicontinuous [m : MetricSpace L] [RankMetric L] :
    UpperSemicontinuous (fun x => D x) := by
  cases (metric_eq_ranked (m := m))
  exact D.usc

/-- Total degree at top. -/
def total : ℝ := (D ⊤).toReal

@[simp]
theorem coe_total : (D.total : EReal) = D ⊤ :=
  EReal.coe_toReal (D.ne_top _) D.top_ne_bot

/-- Net objective at rate t. -/
def net (t : ℝ) (x : L) : EReal :=
  D x - ↑(t * rk x)

/-- Best net objective (a.k.a. call transform of the slope measure). -/
def profit (t : ℝ) : ℝ :=
  (⨆ x, D.net t x).toReal

end Degree
end OAI.NumberTheory.Langlands
