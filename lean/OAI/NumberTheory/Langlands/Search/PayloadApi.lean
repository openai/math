module

public import OAI.NumberTheory.Langlands.RankedGrid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Payload grid

An auxiliary box-to-grid construction. Space coordinates (x and jet) split,
with a one-sided age order. There is also a bottom atom for the unused part
of the register.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Payload
open MeasureTheory Set

variable {ι : Type}

abbrev Pt (ι : Type) := ℝ × ℝ × (ι → ℝ)

def Ω (ι : Type) := Unit ⊕ Pt ι

instance : MeasurableSpace (Ω ι) := inferInstanceAs (MeasurableSpace (Unit ⊕ Pt ι))

def point (p : Pt ι) : Ω ι := Sum.inr p

instance : LE (Ω ι) where
  le
    | Sum.inl _, _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 = q.2.2

lemma point_le {p q : Pt ι} :
    point p ≤ point q ↔ p.1 = q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 = q.2.2 := Iff.rfl

instance : PartialOrder (Ω ι) where
  le_refl p := by
    cases p
    · trivial
    · exact ⟨rfl, le_rfl, rfl⟩
  le_trans p q r h g := by
    cases p
    · trivial
    cases q
    · cases h
    cases r
    · cases g
    exact ⟨h.1.trans g.1, g.2.1.trans h.2.1, h.2.2.trans g.2.2⟩
  le_antisymm p q h g := by
    cases p <;> cases q
    · rfl
    · cases g
    · cases h
    · exact congrArg Sum.inr (Prod.ext h.1 (Prod.ext (g.2.1.antisymm h.2.1) h.2.2))

instance : OrderBot (Ω ι) where
  bot := Sum.inl ()
  bot_le p := by cases p <;> trivial

@[simp] lemma not_point_le_bot (p : Pt ι) : ¬ point p ≤ ⊥ := not_false

@[elab_as_elim] lemma induction {motive : Ω ι → Prop} (x : Ω ι)
    (bot : motive ⊥) (pt : ∀ p, motive (point p)) : motive x := by
  cases x
  · exact bot
  · exact pt _

@[fun_prop] lemma measurable_point : Measurable (point (ι := ι)) := measurable_inr

lemma measurableSet_iff {s : Set (Ω ι)} : MeasurableSet s ↔ MeasurableSet (point ⁻¹' s) :=
  measurableSet_sum_iff.trans (and_iff_right (Set.to_countable _).measurableSet)

lemma measurable_of_point {α : Type*} [MeasurableSpace α] {f : Ω ι → α}
    (h : Measurable (fun p => f (point p))) : Measurable f :=
  fun _ hs => measurableSet_iff.mpr (h hs)

def cases {α : Type*} (b : α) (f : Pt ι → α) : Ω ι → α := Sum.elim (fun _ => b) f

@[simp] lemma cases_point {α : Type*} (b : α) (f : Pt ι → α) (p) :
    cases b f (point p) = f p := rfl

@[simp] lemma cases_bot {α : Type*} (b : α) (f : Pt ι → α) : cases b f ⊥ = b := rfl

structure Cell (ι : Type) where
  x : ℝ
  x' : ℝ
  t : ℝ
  a : ι → ℝ
  b : ι → ℝ

namespace Cell

variable (C D : Cell ι)

def jets : Set (ι → ℝ) := univ.pi fun i => Ioc (C.a i) (C.b i)

def region : Set (Pt ι) := Ioc C.x C.x' ×ˢ Ioc 0 C.t ×ˢ C.jets

def event : Set (Ω ι) := point '' (Ioc C.x C.x' ×ˢ Iic C.t ×ˢ C.jets)

lemma point_mem_event (p) :
    point p ∈ C.event ↔ p.1 ∈ Ioc C.x C.x' ∧ p.2.1 ≤ C.t ∧ p.2.2 ∈ C.jets :=
  (show Function.Injective (point (ι := ι)) from Sum.inr_injective).mem_set_image

@[simp] lemma bot_notMem_event : (⊥ : Ω ι) ∉ C.event := by
  rintro ⟨_, _, h⟩
  cases h

lemma measurableSet_jets [Finite ι] : MeasurableSet C.jets :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

lemma upperEvent [Finite ι] : UpperEvent C.event := by
  refine ⟨(measurableSet_Ioc.prod (measurableSet_Iic.prod C.measurableSet_jets)).inr_image, ?_⟩
  intro x y h hx
  obtain ⟨p, -, rfl⟩ := id hx
  induction y using Payload.induction with
  | bot => cases h
  | pt q =>
    obtain ⟨e, a, f⟩ := point_le.mp h
    obtain ⟨u, v, w⟩ := (C.point_mem_event p).mp hx
    exact (C.point_mem_event q).mpr ⟨e ▸ u, a.trans v, f ▸ w⟩

def weight [Fintype ι] : ℝ :=
  (C.x' - C.x) * C.t * ∏ i, (C.b i - C.a i)

structure Valid : Prop where
  x_le : C.x ≤ C.x'
  nonneg : 0 ≤ C.t
  le : C.a ≤ C.b

structure Inside : Prop where
  left : D.x ≤ C.x
  right : C.x' ≤ D.x'
  time : C.t ≤ D.t
  lo : D.a ≤ C.a
  hi : C.b ≤ D.b

def Sub : Prop := C.Valid ∧ C.Inside D

end Cell

variable [Fintype ι]

/-- Reference measure on a payload with frame `F`, density `c`, total mass `r`. -/
def law (F : Cell ι) (c r : ℝ) : Measure (Ω ι) :=
  ENNReal.ofReal c • (volume.restrict F.region).map point +
    ENNReal.ofReal (r - c * F.weight) • Measure.dirac ⊥

variable {L : Type} [CompleteLattice L] [Ranked L]

structure Data (F : Cell ι) (c : ℝ) (cut : Cell ι → L) : Prop where
  valid : F.Valid
  nonneg : 0 ≤ c
  mono {C D} : C.Sub F → D.Sub F → C.Inside D → cut C ≤ cut D
  rank {C} : C.Sub F → rk (cut C) = c * C.weight
  disj {C D} : C.Sub F → D.Sub F →
    (C.x' ≤ D.x ∨ ∃ i, C.b i ≤ D.a i) → cut C ⊓ cut D = ⊥

end OAI.NumberTheory.Langlands.Search.Payload

namespace OAI.NumberTheory.Langlands.Search

open Payload

class PayloadResults : Prop where
  exists_grid {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
      {F : Cell ι} {c : ℝ} {cut : Cell ι → L} :
    Data F c cut →
      ∃ G : Grid (Ω ι) L, G.law = law F c (rk (⊤ : L)) ∧
        ∀ C : Cell ι, C.Sub F → G.cut C.event = cut C

end OAI.NumberTheory.Langlands.Search
