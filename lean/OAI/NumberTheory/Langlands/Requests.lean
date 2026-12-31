module

public import OAI.NumberTheory.Langlands.LabelCat.LabelSensor
public import OAI.NumberTheory.Langlands.LMSPull
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-!
# The budget for measurement requests

Paper 1 realization Q. Here is the realization hypothesis `Requests.Budget`.
It is designed to depend only on metric systems. For arithmetic realization,
use the cone system of old generic flags (`S` below), with the section of old HN flags.

* `L : LabelCat C G` describes the category of labelled rows; sensor groupoid `G`.
* `M i` is an aggregate cone LMS on labelled rows, mapping to concrete `T i` by
  a solar map `R i`. E.g. `M i` can be the Tits system of `T i`, disintegration induced
  by that of `T i`.
* `e i : S.Embedding ((M i).pull L.inclR)` maps old flags into `M i`.
* Probability units. `target e f X i` is f ⊗ X in `M i`, `test e i g y` is g(y ⊗ 0).
  Work directly on row `old(A) * sensor(s)`.
* We assume the requested points already centered, as will hold in our application.
  The budget test then needs only mean-zero y.
* In the application `C` has a single grade, and `G.Pi0` must be cancellative.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
open scoped SG
open MeasureTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0, 0}} (L : LabelCat C G) [L.Law]

namespace LabelCat

@[instance_reducible] def inclR : RowFun C L.cat where
  toTFun := L.incl
  grade := (MonoidHom.id _).prod 1
  active A := (L.rMk A G.one).active
  dim _ := rfl

theorem inclR_row (A) : L.inclR.row A = L.rMk A G.one := rfl

abbrev cell (A : Row C) (s : G) := L.inclR.row A * L.sensorRow s

end LabelCat

namespace ArithmeticIntersections

variable {I : Type}

/-- Families of measurement requests. -/
structure Requests (M : I → LMS L.cat) where
  cap (s : G) : (∀ i, M i (L.sensorRow s)) → ℝ → Prop
  zero (s : G) : cap s 0 0
  centered {s X c} (hx : cap s X c) (i) : (M i).Centered (X i)
  scale {s X c} (hx : cap s X c) (r : ℝ) (hr : 0 < r) :
    ∃ d, cap s (fun i => dilate r (X i)) d
  mul {s t X Y c d} (hx : cap s X c) (hy : cap t Y d) :
    cap (s ⋄₉ t) (fun i => (M i).act (L.sensorMul s t) ((M i).mul (X i) (Y i))) (c + d)

namespace Requests

variable {L} {S : LMS C} {M T : I → LMS L.cat}
  (q : Requests L M)
  (e : ∀ i, S.Embedding ((M i).pull L.inclR))
  (p : ∀ A, S A)
  (R : ∀ i, (M i).Solar (T i))
  {A : Row C} {s : G}

def target (f : S A) (X : ∀ i, M i (L.sensorRow s)) (i) : M i (L.cell A s) :=
  (M i).mul (e i f) (X i)

def test (i) (g : (L.cell A s).Iso (L.cell A s)) (y : S A) : M i (L.cell A s) :=
  (M i).act g ((M i).mul (e i y) 0)

variable [Fintype I]

/-- Budget test against a given sample disintegration at i. -/
def BudgetAt (i : I)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {fiber : Ω → LMS L.cat} (d : (M i).Disintegration μ fiber) : Prop :=
  ∀ {A} (f y : S A) (_ : S.Split f) (_ : rk f = 0)
    (_ : S.Split y) (_ : rk y = 0)
    {s X c} (_ : q.cap s X c)
    (g : (L.cell A s).Iso (L.cell A s)),
    ∀ᵐ ω ∂μ,
      (∑ j, (R j).J (target e f X j) (R j (test e j g y))) -
        pairing (d.rep (target e f X i) ω)
          (d.rep (test e i g (coneAdd (p A) (dilate (Fintype.card I) y))) ω)
      ≤ c - pairing f (p A)

/-- Budget: at every place samples are given satisfying the budget test. -/
def Budget : Prop :=
  ∀ i : I, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (fiber : Ω → LMS L.cat) (d : (M i).Disintegration μ fiber),
    (∀ ω, (fiber ω).Cone) ∧ (∀ ω, (fiber ω).Pure) ∧ q.BudgetAt e p R i d

end Requests
end ArithmeticIntersections
end
end OAI.NumberTheory.Langlands
