module

public import Mathlib.MeasureTheory.Measure.Real
public import OAI.NumberTheory.Langlands.Mask.Basic

/-!
# Regular masks as sets

In this development a regular set is measurable with null boundary.
A Jordan mask is a regular set with compact closure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

structure RegularSet (μ : Measure X) (s : Set X) : Prop where
  measurableSet : MeasurableSet s
  null : μ (frontier s) = 0

structure IsJordan (μ : Measure X) (s : Set X) : Prop extends RegularSet μ s where
  compact : IsCompact (closure s)

namespace RegularSet

variable {μ : Measure X} {s t : Set X}

lemma empty : RegularSet μ ∅ := ⟨.empty, by simp⟩

lemma univ : RegularSet μ univ := ⟨.univ, by simp⟩

lemma compl (hs : RegularSet μ s) : RegularSet μ sᶜ :=
  ⟨hs.1.compl, by rw [frontier_compl, hs.2]⟩

lemma union (hs : RegularSet μ s) (ht : RegularSet μ t) : RegularSet μ (s ∪ t) :=
  ⟨hs.1.union ht.1, measure_mono_null (frontier_union_subset s t)
    (measure_union_null (measure_mono_null inter_subset_left hs.2)
      (measure_mono_null inter_subset_right ht.2))⟩

lemma inter (hs : RegularSet μ s) (ht : RegularSet μ t) : RegularSet μ (s ∩ t) := by
  simpa using (hs.compl.union ht.compl).compl

lemma sdiff (hs : RegularSet μ s) (ht : RegularSet μ t) : RegularSet μ (s \ t) :=
  hs.inter ht.compl

end RegularSet

namespace IsJordan

variable {μ : Measure X} {s t : Set X}

lemma empty : IsJordan μ ∅ := ⟨.empty, by simp⟩

lemma union (hs : IsJordan μ s) (ht : IsJordan μ t) : IsJordan μ (s ∪ t) :=
  ⟨hs.1.union ht.1, by rw [closure_union]; exact hs.2.union ht.2⟩

lemma mono (hs : IsJordan μ s) (ht : RegularSet μ t) (h : t ⊆ s) : IsJordan μ t :=
  ⟨ht, hs.2.of_isClosed_subset isClosed_closure (closure_mono h)⟩

lemma inter_reg (hs : IsJordan μ s) (ht : RegularSet μ t) : IsJordan μ (s ∩ t) :=
  hs.mono (hs.1.inter ht) inter_subset_left

lemma sdiff_reg (hs : IsJordan μ s) (ht : RegularSet μ t) : IsJordan μ (s \ t) :=
  hs.inter_reg ht.compl

lemma measure_lt_top [IsFiniteMeasureOnCompacts μ] (hs : IsJordan μ s) : μ s < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure) hs.2.measure_lt_top

end IsJordan

structure Jordan (μ : Measure X) where
  carrier : Set X
  property : IsJordan μ carrier

namespace Jordan

variable {μ : Measure X}

instance : SetLike (Jordan μ) X where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

protected lemma isJordan (s : Jordan μ) : IsJordan μ s := s.property

protected lemma measurableSet (s : Jordan μ) : MeasurableSet (s : Set X) :=
  s.isJordan.measurableSet

protected lemma finite (s : Jordan μ) [IsFiniteMeasureOnCompacts μ] : μ s ≠ ⊤ :=
  s.isJordan.measure_lt_top.ne

@[ext] lemma ext {s t : Jordan μ} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := SetLike.ext h

instance : GeneralizedBooleanAlgebra (Jordan μ) :=
  letI : LE (Jordan μ) := ⟨fun s t ↦ (s : Set X) ≤ t⟩
  letI : LT (Jordan μ) := ⟨fun s t ↦ (s : Set X) < t⟩
  letI : Max (Jordan μ) := ⟨fun s t ↦ ⟨_, s.isJordan.union t.isJordan⟩⟩
  letI : Min (Jordan μ) := ⟨fun s t ↦ ⟨_, s.isJordan.inter_reg t.isJordan.1⟩⟩
  letI : SDiff (Jordan μ) := ⟨fun s t ↦ ⟨_, s.isJordan.sdiff_reg t.isJordan.1⟩⟩
  letI : Bot (Jordan μ) := ⟨⟨_, .empty⟩⟩
  Function.Injective.generalizedBooleanAlgebra _ SetLike.coe_injective .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)

instance : IsConcreteLE (Jordan μ) X := ⟨Iff.rfl⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : Jordan μ) : Set X) = ∅ := rfl

@[simp, norm_cast] lemma coe_sup (x y : Jordan μ) :
    (↑(x ⊔ y) : Set X) = (x : Set X) ∪ (y : Set X) := rfl

@[simp, norm_cast] lemma coe_inf (x y : Jordan μ) :
    (↑(x ⊓ y) : Set X) = (x : Set X) ∩ (y : Set X) := rfl

@[simp, norm_cast] lemma coe_sdiff (x y : Jordan μ) :
    (↑(x \ y) : Set X) = (x : Set X) \ (y : Set X) := rfl

lemma disjoint {x y : Jordan μ} : Disjoint x y ↔ Disjoint (x : Set X) (y : Set X) := by
  rw [disjoint_iff, disjoint_iff, ← SetLike.coe_set_eq]
  rfl

lemma maskAdd_measure (μ : Measure X) : Mask.Add (fun s : Jordan μ ↦ μ s) :=
  ⟨by simp, fun _ t h ↦ measure_union (disjoint.mp h) t.measurableSet⟩

lemma maskAdd_real (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    Mask.Add (fun s : Jordan μ ↦ μ.real s) :=
  ⟨by simp, fun s t h ↦ measureReal_union (disjoint.mp h) t.measurableSet s.finite t.finite⟩

@[simp] lemma notMem_bot (x : X) : x ∉ (⊥ : Jordan μ) := notMem_empty x

@[simp] lemma mem_sup (x : X) (s t : Jordan μ) : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t := Iff.rfl

@[simp] lemma mem_inf (x : X) (s t : Jordan μ) : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

@[simp] lemma mem_sdiff (x : X) (s t : Jordan μ) : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := Iff.rfl

@[simp] lemma mem_finsetSup (x : X) {ι : Type*} (s : Finset ι) (f : ι → Jordan μ) :
    x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [ih]

lemma mem_part {Ω : Jordan μ} (p : Finpartition Ω) {x : X} (hx : x ∈ Ω) :
    ∃! s, s ∈ p.parts ∧ x ∈ s := by
  obtain ⟨s, hs, hxs⟩ := (mem_finsetSup x p.parts id).mp (by rwa [p.sup_parts])
  exact ⟨s, ⟨hs, hxs⟩, fun _ ⟨ht, hxt⟩ ↦ by
    by_contra h
    exact disjoint_left.mp (disjoint.mp <| p.disjoint ht hs h) hxt hxs⟩

end Jordan
end OAI.NumberTheory.Langlands
