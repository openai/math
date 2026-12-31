module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Partial meters

A `PMeter` on α labels a subobject `carrier` of α. We keep `cell` values
in α itself (not typed in the subinterval), to simplify comparisons across
varying carriers, joins of subfamilies and specialization. API adapted
from `OAI.NumberTheory.Langlands.Meter.Basic`; wrapper converting to Meter on the
appropriate interval allows reuse.

See Paper 8 packet marker meters.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

structure PMeter (α : Type*) (S : Type*) [Lattice α] [BoundedOrder α] [Ranked α]
    [MeasurableSpace S] where
  cell : Set S → α
  measure : Measure S
  cell_empty : cell ∅ = ⊥
  cell_inter : ∀ {s t}, MeasurableSet s → MeasurableSet t → cell (s ∩ t) = cell s ⊓ cell t
  cell_union : ∀ {s t}, MeasurableSet s → MeasurableSet t → cell (s ∪ t) = cell s ⊔ cell t
  cell_not_meas : ∀ {s}, ¬ MeasurableSet s → cell s = ⊥
  measure_apply : ∀ {s}, MeasurableSet s → measure s = ENNReal.ofReal (rk (cell s) - rk (⊥ : α))

namespace PMeter

attribute [simp] cell_empty

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S : Type*} {T : Type*} [MeasurableSpace S] [MeasurableSpace T]

@[ext] theorem ext {m n : PMeter α S}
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
def ofCell (c : Set S → α) (μ : Measure S) (he : c ∅ = ⊥)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∩ t) = c s ⊓ c t)
    (hs : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∪ t) = c s ⊔ c t)
    (hr : ∀ {s}, MeasurableSet s → μ s = ENNReal.ofReal (rk (c s) - rk (⊥ : α))) :
    PMeter α S where
  cell s := if MeasurableSet s then c s else ⊥
  measure := μ
  cell_empty := (ite_eq_left MeasurableSet.empty).trans he
  cell_inter a b := by rw [ite_eq_left (a.inter b), ite_eq_left a, ite_eq_left b, hi a b]
  cell_union a b := by rw [ite_eq_left (a.union b), ite_eq_left a, ite_eq_left b, hs a b]
  cell_not_meas h := ite_eq_right h
  measure_apply a := by rw [ite_eq_left a, hr a]

theorem cell_ofCell {c : Set S → α} {μ he hi hs hr} {s} (h : MeasurableSet s) :
    (ofCell c μ he hi hs hr).cell s = c s := ite_eq_left h

@[simp] theorem measure_ofCell (c : Set S → α) (μ he hi hs hr) :
    (ofCell c μ he hi hs hr).measure = μ := rfl

variable (m : PMeter α S)

def carrier : α := m.cell univ

@[simp] theorem cell_univ : m.cell univ = m.carrier := rfl

theorem measure_univ : m.measure univ = ENNReal.ofReal (rk m.carrier - rk (⊥ : α)) := by
  rw [m.measure_apply MeasurableSet.univ, m.cell_univ]

instance : IsFiniteMeasure m.measure where
  measure_univ_lt_top := by rw [measure_univ]; exact ENNReal.ofReal_lt_top

/-- Law in probability units (zero in a trivial lattice). -/
def law : Measure S :=
  (m.measure univ)⁻¹ • m.measure

/-- Apply a measurable function to the label. -/
def map (f : S → T) (hf : Measurable f) : PMeter α T :=
  ofCell (fun s ↦ m.cell (f ⁻¹' s)) (m.measure.map f) m.cell_empty
    (fun hs ht ↦ m.cell_inter (hf hs) (hf ht))
    (fun hs ht ↦ m.cell_union (hf hs) (hf ht))
    (fun hs ↦ (Measure.map_apply hf hs).trans (m.measure_apply (hf hs)))

theorem cell_map {f : S → T} {hf : Measurable f} {s : Set T} (hs : MeasurableSet s) :
    (m.map f hf).cell s = m.cell (f ⁻¹' s) := cell_ofCell hs

@[simp] theorem measure_map (f : S → T) (hf : Measurable f) :
    (m.map f hf).measure = m.measure.map f := rfl

/-- First marginal. -/
def fst (p : PMeter α (S × T)) : PMeter α S := p.map Prod.fst measurable_fst

/-- Second marginal. -/
def snd (p : PMeter α (S × T)) : PMeter α T := p.map Prod.snd measurable_snd

@[simp] theorem carrier_map (f : S → T) (hf : Measurable f) :
    (m.map f hf).carrier = m.carrier := cell_map _ MeasurableSet.univ

@[simp] theorem carrier_fst (p : PMeter α (S × T)) :
    p.fst.carrier = p.carrier := carrier_map ..

@[simp] theorem carrier_snd (p : PMeter α (S × T)) :
    p.snd.carrier = p.carrier := carrier_map ..

instance : PartialOrder (PMeter α S) :=
  PartialOrder.lift cell fun _ _ h => ext fun s _ => congrFun h s

theorem le_def {m n : PMeter α S} :
    m ≤ n ↔ ∀ s, m.cell s ≤ n.cell s := Iff.rfl

instance : OrderBot (PMeter α S) where
  bot := {
    cell := fun _ => ⊥
    measure := 0
    cell_empty := rfl
    cell_union := fun _ _ => (sup_idem _).symm
    cell_inter := fun _ _ => (inf_idem _).symm
    cell_not_meas := fun _ => rfl
    measure_apply := fun _ => by simp }
  bot_le _ := fun _ => bot_le

@[simp] theorem cell_bot (s : Set S) : (⊥ : PMeter α S).cell s = ⊥ := rfl

@[simp] theorem carrier_bot : (⊥ : PMeter α S).carrier = ⊥ := rfl

@[simp] theorem measure_bot : (⊥ : PMeter α S).measure = 0 := rfl

def Splits (x : α) : Prop :=
  ∀ s, MeasurableSet s → (x ⊓ m.cell s) ⊔ (x ⊓ m.cell sᶜ) = x

variable (n : PMeter α T)

def Commute : Prop :=
  m.carrier = n.carrier ∧ ∀ t, MeasurableSet t → m.Splits (n.cell t)

def Joint : Prop :=
  ∃ p : PMeter α (S × T), p.fst = m ∧ p.snd = n

open Classical in
def prod : PMeter α (S × T) :=
  if h : m.Joint n then h.choose else ⊥

/-- Fit the first meter inside the second. -/
def Fits : Prop :=
  ∃ p : PMeter α (S × T), p.fst = m ∧ p.snd ≤ n

open Classical in
def pair : PMeter α (S × T) :=
  if h : m.Fits n then h.choose else ⊥

variable {m n}

theorem Joint.fst (h : m.Joint n) : (m.prod n).fst = m := by
  rw [prod, dite_eq_left h]
  exact h.choose_spec.1

theorem Joint.snd (h : m.Joint n) : (m.prod n).snd = n := by
  rw [prod, dite_eq_left h]
  exact h.choose_spec.2

theorem Fits.fst (h : m.Fits n) : (m.pair n).fst = m := by
  rw [pair, dite_eq_left h]
  exact h.choose_spec.1

theorem Fits.snd (h : m.Fits n) : (m.pair n).snd ≤ n := by
  rw [pair, dite_eq_left h]
  exact h.choose_spec.2

end PMeter
end OAI.NumberTheory.Langlands
