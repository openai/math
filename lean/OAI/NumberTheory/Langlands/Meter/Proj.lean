module

public import OAI.NumberTheory.Langlands.Meter.Cell
public import OAI.NumberTheory.Langlands.Sb.Project
import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Event projections
-/

@[expose] public section
noncomputable section

open Set
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.Meter

variable {C : Ac} [Abel C] {X Y : C} [Ranked (Sb X)] [Ranked (Sb Y)]
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable (m : Meter (Sb X) S) {a b : Set S}

open Classical in
/-- Event projector (zero for nonmeasurable sets). -/
def proj (a : Set S) : Mor X X :=
  if ha : MeasurableSet a then Sb.project _ _ (m.cell_isCompl ha) else 0

theorem proj_eq_project (ha : MeasurableSet a) :
    m.proj a = Sb.project _ _ (m.cell_isCompl ha) :=
  dite_eq_left ha

theorem proj_not_meas (ha : ¬MeasurableSet a) : m.proj a = 0 := dite_eq_right ha

theorem proj_eq_iff (ha : MeasurableSet a) {x y} :
    m.proj a x = y ↔ y ∈ m.cell a ∧ x - y ∈ m.cell aᶜ := by
  rw [m.proj_eq_project ha]
  exact Sb.project_eq_iff _

@[simp] theorem proj_mem (a) (x) : m.proj a x ∈ m.cell a := by
  by_cases ha : MeasurableSet a
  · exact ((m.proj_eq_iff ha).mp rfl).1
  simp [m.proj_not_meas ha]

@[simp] theorem proj_eq_self (a) (x) : m.proj a x = x ↔ x ∈ m.cell a := by
  by_cases ha : MeasurableSet a
  · simp [m.proj_eq_iff ha]
  simp [m.proj_not_meas ha, m.cell_not_meas ha, eq_comm]

theorem proj_eq_zero (ha : MeasurableSet a) (x) :
    m.proj a x = 0 ↔ x ∈ m.cell aᶜ := by
  simp [m.proj_eq_iff ha]

@[simp] theorem proj_range (a) : (m.proj a).range = m.cell a := by
  ext x
  exact ⟨by rintro ⟨x, rfl⟩; simp, fun h => ⟨x, (m.proj_eq_self _ _).mpr h⟩⟩

theorem proj_ker (ha : MeasurableSet a) : (m.proj a).ker = m.cell aᶜ := by
  ext; exact m.proj_eq_zero ha _

@[simp] theorem proj_empty : m.proj ∅ = 0 := by
  apply Mor.ext; intro; simp [m.proj_eq_zero .empty]

@[simp] theorem proj_univ : m.proj univ = aid X := by
  apply Mor.ext; intro; simp

theorem proj_compl (ha : MeasurableSet a) :
    m.proj aᶜ = aid X - m.proj a := by
  apply Mor.ext; intro x
  rw [m.proj_eq_iff ha.compl, Mor.sub_apply, Mor.aid_apply]
  exact ⟨((m.proj_eq_iff ha).mp rfl).2, by simp⟩

@[simp] theorem proj_idem (a) : m.proj a ≫ₐ m.proj a = m.proj a := by
  apply Mor.ext; intro; simp

@[simp] theorem incl_proj (a) :
    (m.cell a).incl ≫ₐ m.proj a = (m.cell a).incl := by
  apply Mor.ext; intro; simp

theorem compl_incl_proj (ha : MeasurableSet a) :
    (m.cell aᶜ).incl ≫ₐ m.proj a = 0 := by
  apply Mor.ext; intro; simp [m.proj_eq_zero ha]

theorem proj_natural (n : Meter (Sb Y) S) (ha : MeasurableSet a) {f : Mor X Y}
    (h : f.Sends (m.cell a) (n.cell a)) (hc : f.Sends (m.cell aᶜ) (n.cell aᶜ)) :
    m.proj a ≫ₐ f = f ≫ₐ n.proj a := by
  rw [proj_eq_project _ ha, proj_eq_project _ ha]
  exact Sb.project_natural _ _ h hc

theorem splits_iff_proj_sends (U : Sb X) :
    m.Splits U ↔ ∀ a, (m.proj a).Sends U U := by
  constructor
  · intro h a
    by_cases ha : MeasurableSet a
    · intro x hx
      rw [← h a ha] at hx
      obtain ⟨y, hy, hz⟩ := Sb.mem_sup_iff.mp hx
      rw [(m.proj_eq_iff ha).mpr ⟨hy.2, hz.2⟩]
      exact hy.1
    intro x _
    simp [m.proj_not_meas ha]
  · intro h a ha
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x hx
    have he := h a hx
    exact Sb.mem_sup_iff.mpr
      ⟨_, ⟨he, m.proj_mem _ _⟩, U.sub_mem hx he, ((m.proj_eq_iff ha).mp rfl).2⟩

variable {m}

theorem Splits.proj_sends {U : Sb X} (h : m.Splits U) (a) : (m.proj a).Sends U U :=
  (m.splits_iff_proj_sends U).mp h a

theorem Commute.proj {n : Meter (Sb X) T} (h : m.Commute n) (a b) :
    m.proj a ≫ₐ n.proj b = n.proj b ≫ₐ m.proj a := by
  by_cases hb : MeasurableSet b
  · exact (n.proj_natural n hb ((h b hb).proj_sends a) ((h _ hb.compl).proj_sends a)).symm
  simp [n.proj_not_meas hb]

variable (m)

theorem proj_inter (ha : MeasurableSet a) (hb : MeasurableSet b) :
    m.proj (a ∩ b) = m.proj a ≫ₐ m.proj b := by
  apply Mor.ext
  intro x
  rw [proj_eq_iff _ (ha.inter hb), cell_inter _ ha hb, compl_inter,
    cell_union _ ha.compl hb.compl, Mor.seq_apply]
  refine ⟨⟨(m.splits_cell _).proj_sends b (m.proj_mem _ _), m.proj_mem _ _⟩, ?_⟩
  refine Sb.mem_sup_iff.mpr ⟨_, ((m.proj_eq_iff ha (x := x)).mp rfl).2, ?_⟩
  simpa using ((m.proj_eq_iff hb (x := m.proj a x)).mp rfl).2

theorem proj_map {f : S → T} (hf : Measurable f) {a} (ha : MeasurableSet a) :
    (m.map f hf).proj a = m.proj (f ⁻¹' a) := by
  apply Mor.ext
  intro x
  rw [proj_eq_iff _ ha, cell_map _ ha, cell_map _ ha.compl, preimage_compl]
  exact (m.proj_eq_iff (hf ha)).mp rfl

theorem proj_union (ha : MeasurableSet a) (hb : MeasurableSet b) :
    m.proj (a ∪ b) = m.proj a + m.proj b - m.proj (a ∩ b) := by
  rw [← compl_compl (a ∪ b), proj_compl _ (ha.union hb).compl, compl_union,
    proj_inter _ ha.compl hb.compl, proj_compl _ ha, proj_compl _ hb, proj_inter _ ha hb]
  simp [Mor.sub_seq, Mor.seq_sub]
  abel

/-- Enough to give range control on a map and its assumed complement. -/
theorem proj_eq_of_range (ha : MeasurableSet a) (e : Mor X X)
    (he : e.range ≤ m.cell a) (hc : (aid _ - e).range ≤ m.cell aᶜ) :
    m.proj a = e := by
  apply Mor.ext
  intro x
  rw [proj_eq_iff _ ha]
  exact ⟨he ⟨_, rfl⟩, hc ⟨x, by simp⟩⟩

theorem proj_rect (q : Meter (Sb X) (S × T)) {b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
    q.proj (a ×ˢ b) = q.fst.proj a ≫ₐ q.snd.proj b := by
  rw [fst, snd, proj_map _ _ ha, proj_map _ _ hb]
  exact q.proj_inter (measurable_fst ha) (measurable_snd hb)

theorem Joint.proj_prod {m : Meter (Sb X) S} {n : Meter (Sb X) T} (h : m.Joint n)
    {b} (ha : MeasurableSet a) (hb : MeasurableSet b) :
    (m.prod n).proj (a ×ˢ b) = m.proj a ≫ₐ n.proj b := by
  rw [proj_rect _ ha hb, h.fst_prod, h.snd_prod]

end OAI.NumberTheory.Langlands.Meter
