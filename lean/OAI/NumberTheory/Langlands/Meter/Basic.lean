module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Meter: measurable label on an object, via its ranked lattice of cuts

See P1 ambient (amb:meter, amb:labels), P2 labels.

A label is encoded as event cells: these give a lattice map on measurable
sets, with lengths a (σ-additive) measure. Thus any finite partition gives a
decomposition into a direct sum, compatible with refinement. In a subobject
lattice, an ordered complementary pair gives an idempotent, so this describes
precisely the decompositions of the manuscript; additional constraints (like
integrality) can be placed on cells as needed.

The `measure` is unnormalized, the `law` normalized (probability in nonzero
rank). We work on a bounded ranked lattice, **not** assuming completeness nor
`rk ⊥ = 0` by default. We only require standard Borel targets when needed.

* `m.map f hf`: push label through a measurable function.
* `m.Splits x`: x decomposes according to binary cells.
* `m.Commute n`: cells of n decompose according to cells of m.
* `m.Joint n`: there exists a label on the product giving m and n as marginals.
* `m.prod n`: joint meter when it exists, junk otherwise.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

universe u v

/-- Measurable label in the bounded ranked lattice `α`. -/
structure Meter (α : Type u) (S : Type v) [Lattice α] [BoundedOrder α] [Ranked α]
    [MeasurableSpace S] where
  /-- Cell of a measurable event (bot for nonmeasurable sets). -/
  cell : Set S → α
  /-- Measure given by the ranks of cells. -/
  measure : Measure S
  cell_empty : cell ∅ = ⊥
  cell_univ : cell univ = ⊤
  cell_inter : ∀ {s t}, MeasurableSet s → MeasurableSet t → cell (s ∩ t) = cell s ⊓ cell t
  cell_union : ∀ {s t}, MeasurableSet s → MeasurableSet t → cell (s ∪ t) = cell s ⊔ cell t
  cell_not_meas : ∀ {s}, ¬ MeasurableSet s → cell s = ⊥
  measure_apply : ∀ {s}, MeasurableSet s → measure s = ENNReal.ofReal (rk (cell s) - rk (⊥ : α))

namespace Meter

attribute [simp] cell_empty cell_univ

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

@[ext] theorem ext {m n : Meter α S}
    (h : ∀ s, MeasurableSet s → m.cell s = n.cell s) : m = n := by
  classical
  have hc : m.cell = n.cell := funext fun s ↦
    if hs : MeasurableSet s then h s hs
    else (m.cell_not_meas hs).trans (n.cell_not_meas hs).symm
  have hμ : m.measure = n.measure := by
    refine Measure.ext fun s hs ↦ ?_
    rw [m.measure_apply hs, n.measure_apply hs, hc]
  cases m; cases n
  congr

open Classical in
/-- Constructor ignoring behavior on nonmeasurable sets. -/
def ofCell (c : Set S → α) (μ : Measure S) (he : c ∅ = ⊥) (hu : c univ = ⊤)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∩ t) = c s ⊓ c t)
    (hs : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∪ t) = c s ⊔ c t)
    (hr : ∀ {s}, MeasurableSet s → μ s = ENNReal.ofReal (rk (c s) - rk (⊥ : α))) :
    Meter α S where
  cell s := if MeasurableSet s then c s else ⊥
  measure := μ
  cell_empty := (ite_eq_left MeasurableSet.empty).trans he
  cell_univ := (ite_eq_left MeasurableSet.univ).trans hu
  cell_inter a b := by rw [ite_eq_left (a.inter b), ite_eq_left a, ite_eq_left b, hi a b]
  cell_union a b := by rw [ite_eq_left (a.union b), ite_eq_left a, ite_eq_left b, hs a b]
  cell_not_meas h := ite_eq_right h
  measure_apply a := by rw [ite_eq_left a, hr a]

theorem cell_ofCell {c : Set S → α} {μ he hu hi hs hr} {s} (h : MeasurableSet s) :
    (ofCell c μ he hu hi hs hr).cell s = c s := ite_eq_left h

@[simp] theorem measure_ofCell (c : Set S → α) (μ he hu hi hs hr) :
    (ofCell c μ he hu hi hs hr).measure = μ := rfl

variable (m : Meter α S)

theorem measure_univ : m.measure univ = ENNReal.ofReal (rk (⊤ : α) - rk (⊥ : α)) := by
  rw [m.measure_apply MeasurableSet.univ, m.cell_univ]

instance : IsFiniteMeasure m.measure where
  measure_univ_lt_top := by rw [measure_univ]; exact ENNReal.ofReal_lt_top

/-- Law in probability units (zero in a trivial lattice). -/
def law : Measure S :=
  (m.measure univ)⁻¹ • m.measure

/-- Apply a measurable function to the label. -/
def map (f : S → T) (hf : Measurable f) : Meter α T :=
  ofCell (fun s ↦ m.cell (f ⁻¹' s)) (m.measure.map f) m.cell_empty m.cell_univ
    (fun hs ht ↦ m.cell_inter (hf hs) (hf ht))
    (fun hs ht ↦ m.cell_union (hf hs) (hf ht))
    (fun hs ↦ (Measure.map_apply hf hs).trans (m.measure_apply (hf hs)))

theorem cell_map {f : S → T} {hf : Measurable f} {s : Set T} (hs : MeasurableSet s) :
    (m.map f hf).cell s = m.cell (f ⁻¹' s) := cell_ofCell hs

@[simp] theorem measure_map (f : S → T) (hf : Measurable f) :
    (m.map f hf).measure = m.measure.map f := rfl

/-- First marginal. -/
def fst (p : Meter α (S × T)) : Meter α S := p.map Prod.fst measurable_fst

/-- Second marginal. -/
def snd (p : Meter α (S × T)) : Meter α T := p.map Prod.snd measurable_snd

variable (n : Meter α T)

/-- The cut `x` is a sum of pieces according to each binary label partition. -/
def Splits (x : α) : Prop :=
  ∀ s, MeasurableSet s → (x ⊓ m.cell s) ⊔ (x ⊓ m.cell sᶜ) = x

/-- All binary partitions of the two labels have simultaneous refinements. -/
def Commute : Prop :=
  ∀ t, MeasurableSet t → m.Splits (n.cell t)

/-- There exists a label giving the two labels as marginals. -/
def Joint : Prop :=
  ∃ p : Meter α (S × T), p.fst = m ∧ p.snd = n

open Classical in
/-- Joint label when it exists. -/
def prod : Meter α (S × T) :=
  if h : m.Joint n then h.choose
  else if hs : Nonempty S then n.map (fun x ↦ (hs.some, x)) (measurable_const.prodMk measurable_id)
  else m.map (fun x ↦ (hs ⟨x⟩).elim) (by
    let : IsEmpty S := not_nonempty_iff.mp hs
    exact measurable_of_countable _)

variable {m n}

theorem Joint.fst_prod (h : m.Joint n) : (m.prod n).fst = m := by
  rw [prod, dite_eq_left h]
  exact h.choose_spec.1

theorem Joint.snd_prod (h : m.Joint n) : (m.prod n).snd = n := by
  rw [prod, dite_eq_left h]
  exact h.choose_spec.2

section Const

open Classical
variable (α)

/-- Constant label. -/
def const (x : S) : Meter α S :=
  ofCell (fun s ↦ if x ∈ s then ⊤ else ⊥)
    (ENNReal.ofReal (rk (⊤ : α) - rk (⊥ : α)) • Measure.dirac x)
    (ite_eq_right (notMem_empty x)) (ite_eq_left (mem_univ x))
    (by intro s t _ _; by_cases x ∈ s <;> by_cases x ∈ t <;> simp [*])
    (by intro s t _ _; by_cases x ∈ s <;> by_cases x ∈ t <;> simp [*])
    (by
      intro s hs
      rw [Measure.smul_apply, Measure.dirac_apply' x hs]
      by_cases x ∈ s <;> simp [*])

theorem cell_const (x : S) {s} (hs : MeasurableSet s) [Decidable (x ∈ s)] :
    (const α x).cell s = if x ∈ s then ⊤ else ⊥ := by
  rw [const, cell_ofCell hs]
  congr

theorem measure_const (x : S) :
    (const α x).measure = ENNReal.ofReal (rk (⊤ : α) - rk (⊥ : α)) • Measure.dirac x := rfl

end Const

end Meter
end OAI.NumberTheory.Langlands
