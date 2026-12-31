module

public import OAI.NumberTheory.Langlands.Meter.Basic
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Measure of cells; cell induction and label uniqueness
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (m : Meter α S) {s t : Set S}

open Topology Filter
open scoped symmDiff RankMetric

theorem cell_mono (hs : MeasurableSet s) (ht : MeasurableSet t) (h : s ⊆ t) :
    m.cell s ≤ m.cell t := by
  rw [← inf_eq_left, ← cell_inter m hs ht, inter_eq_self_of_subset_left h]

theorem cell_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    Disjoint (m.cell s) (m.cell t) := by
  rw [disjoint_iff, ← cell_inter m hs ht, h.inter_eq, cell_empty]

theorem cell_isCompl (hs : MeasurableSet s) : IsCompl (m.cell s) (m.cell sᶜ) :=
  ⟨m.cell_disjoint hs hs.compl disjoint_compl_right, by
    rw [codisjoint_iff, ← cell_union m hs hs.compl, union_compl_self, cell_univ]⟩

theorem measureReal_apply (hs : MeasurableSet s) :
    m.measure.real s = rk (m.cell s) - rk (⊥ : α) := by
  rw [Measure.real, measure_apply m hs, ENNReal.toReal_ofReal (sub_nonneg.mpr (rk_mono bot_le))]

theorem gap_cell (hs : MeasurableSet s) (ht : MeasurableSet t) :
    gap (m.cell s) (m.cell t) = m.measure.real (s \ t) := by
  rw [show s \ t = s \ (s ∩ t) by ext; simp_all,
    measureReal_sdiff inter_subset_left (hs.inter ht), m.measureReal_apply hs,
    m.measureReal_apply (hs.inter ht), m.cell_inter hs ht, sub_sub_sub_cancel_right, gap]

theorem rdist_cell (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rdist (m.cell s) (m.cell t) = m.measure.real (s ∆ t) := by
  rw [rdist_eq, symmDiff_eq_sup_sdiff_inf]
  change _ = m.measure.real ((s ∪ t) \ (s ∩ t))
  rw [measureReal_sdiff (inter_subset_left.trans subset_union_left) (hs.inter ht),
    m.measureReal_apply (hs.union ht), m.measureReal_apply (hs.inter ht),
    m.cell_union hs ht, m.cell_inter hs ht, sub_sub_sub_cancel_right]

theorem cell_le_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    m.cell s ≤ m.cell t ↔ s ≤ᵐ[m.measure] t := by
  rw [← gap_eq_zero, gap_cell m hs ht, ae_le_set, measureReal_eq_zero_iff]

theorem cell_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    m.cell s = m.cell t ↔ s =ᵐ[m.measure] t := by
  rw [← rdist_eq_zero, rdist_cell m hs ht, measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]

theorem cell_eq_bot_iff (hs : MeasurableSet s) :
    m.cell s = ⊥ ↔ m.measure s = 0 := by
  rw [← m.cell_empty, cell_eq_iff m hs MeasurableSet.empty, ae_eq_set]
  simp

theorem cell_eq_top_iff (hs : MeasurableSet s) :
    m.cell s = ⊤ ↔ ∀ᵐ x ∂m.measure, x ∈ s := by
  rw [← m.cell_univ, cell_eq_iff m hs MeasurableSet.univ]
  change (∀ᵐ x ∂m.measure, (x ∈ s) = (x ∈ univ)) ↔ _
  simp

section Convergence

variable [MetricSpace α] [RankMetric α]

theorem tendsto_cell_compl {ι : Type*} {l : Filter ι} {u : ι → Set S}
    (hu : ∀ i, MeasurableSet (u i)) (hs : MeasurableSet s)
    (h : Tendsto (fun i ↦ m.cell (u i)) l (𝓝 (m.cell s))) :
    Tendsto (fun i ↦ m.cell (u i)ᶜ) l (𝓝 (m.cell sᶜ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine h.congr fun i ↦ ?_
  rw [dist_eq_rdist, dist_eq_rdist, m.rdist_cell (hu i) hs,
    m.rdist_cell (hu i).compl hs.compl, compl_symmDiff_compl]

theorem tendsto_cell_iUnion {u : ℕ → Set S} (hu : ∀ i, MeasurableSet (u i)) (hm : Monotone u) :
    Tendsto (fun i ↦ m.cell (u i)) atTop (𝓝 (m.cell (⋃ i, u i))) := by
  have h : Tendsto (fun i ↦ m.measure.real (u i)) atTop (𝓝 (m.measure.real (⋃ i, u i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  rw [tendsto_iff_dist_tendsto_zero]
  have h' := h.const_sub (m.measure.real (⋃ i, u i))
  rw [sub_self] at h'
  refine h'.congr fun i ↦ ?_
  have hs := MeasurableSet.iUnion hu
  rw [dist_eq_rdist, rdist_of_le (m.cell_mono (hu i) hs (subset_iUnion u i)),
    measureReal_apply m (hu i), measureReal_apply m hs, sub_sub_sub_cancel_right]

end Convergence

open MeasurableSpace

/-- Induction using binary unions, complements and monotone unions. -/
theorem event_induction {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (p : Set S → Prop) (base : ∀ s ∈ C, p s) (empty : p ∅)
    (compl : ∀ s, MeasurableSet s → p s → p sᶜ)
    (union : ∀ s t, MeasurableSet s → MeasurableSet t → p s → p t → p (s ∪ t))
    (mono : ∀ u : ℕ → Set S, (∀ n, MeasurableSet (u n)) → Monotone u → (∀ n, p (u n)) →
      p (⋃ n, u n)) : ∀ s, MeasurableSet s → p s := by
  cases hC
  refine generateFrom_induction C (fun s _ ↦ p s) (fun s hs _ ↦ base s hs) empty compl ?_
  intro u hu pu
  have ih (n) : MeasurableSet[generateFrom C] (accumulate u n) ∧ p (accumulate u n) := by
    induction n with
    | zero => rw [accumulate_zero_nat]; exact ⟨hu _, pu _⟩
    | succ n ih =>
        rw [accumulate_succ]
        exact ⟨ih.1.union (hu _), union _ _ ih.1 (hu _) ih.2 (pu _)⟩
  rw [← iUnion_accumulate]
  exact mono _ (fun n ↦ (ih n).1) monotone_accumulate fun n ↦ (ih n).2

theorem ext_of_generateFrom {m n : Meter α S} {C : Set (Set S)}
    (hC : generateFrom C = ‹MeasurableSpace S›)
    (base : ∀ s ∈ C, m.cell s = n.cell s ∧ m.cell sᶜ = n.cell sᶜ) :
    m = n := by
  refine ext fun s hs ↦ (event_induction hC
    (fun t ↦ m.cell t = n.cell t ∧ m.cell tᶜ = n.cell tᶜ) base (by simp) ?_ ?_ ?_ s hs).1
  · intro t _ h; simpa using h.symm
  · rintro a b ha hb ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    rw [m.cell_union ha hb, n.cell_union ha hb, compl_union, m.cell_inter ha.compl hb.compl,
      n.cell_inter ha.compl hb.compl, ha1, hb1, ha2, hb2]
    exact ⟨rfl, rfl⟩
  · intro u hu hm h
    let := Ranked.metricSpace α
    have h₁ := m.tendsto_cell_iUnion hu hm
    have h₂ := n.tendsto_cell_iUnion hu hm
    exact ⟨tendsto_nhds_unique (h₁.congr fun i ↦ (h i).1) h₂,
      tendsto_nhds_unique
        ((m.tendsto_cell_compl hu (.iUnion hu) h₁).congr fun i ↦ (h i).2)
        (n.tendsto_cell_compl hu (.iUnion hu) h₂)⟩

/-- If a closed bounded sublattice contains cells and complementary cells
on a generator, it contains all cells. -/
theorem all_cell_of_generateFrom [MetricSpace α] [RankMetric α] {C : Set (Set S)}
    (hC : generateFrom C = ‹MeasurableSpace S›) (p : α → Prop) (hc : IsClosed {x | p x})
    (bot : p ⊥) (top : p ⊤) (hsup : ∀ {x y}, p x → p y → p (x ⊔ y))
    (hinf : ∀ {x y}, p x → p y → p (x ⊓ y))
    (base : ∀ s ∈ C, p (m.cell s) ∧ p (m.cell sᶜ)) (s) : p (m.cell s) := by
  by_cases hs : MeasurableSet s
  swap
  · rw [m.cell_not_meas hs]
    exact bot
  refine (event_induction hC (fun t ↦ p (m.cell t) ∧ p (m.cell tᶜ)) base
    (by simpa using And.intro bot top) ?_ ?_ ?_ s hs).1
  · intro t _ h; simpa using h.symm
  · intro a b ha hb pa pb
    rw [m.cell_union ha hb, compl_union, m.cell_inter ha.compl hb.compl]
    exact ⟨hsup pa.1 pb.1, hinf pa.2 pb.2⟩
  · intro u hu hm pu
    have h := m.tendsto_cell_iUnion hu hm
    exact ⟨hc.mem_of_tendsto h (.of_forall fun i ↦ (pu i).1),
      hc.mem_of_tendsto (m.tendsto_cell_compl hu (.iUnion hu) h) (.of_forall fun i ↦ (pu i).2)⟩

theorem generateFrom_prod_cylinders :
    generateFrom ({t | ∃ s, MeasurableSet s ∧ Prod.fst ⁻¹' s = t} ∪
      {t | ∃ s, MeasurableSet s ∧ Prod.snd ⁻¹' s = t}) =
      (inferInstance : MeasurableSpace (S × T)) := by
  rw [← generateFrom_sup_generateFrom, ← comap_eq_generateFrom, ← comap_eq_generateFrom]
  rfl

theorem cell_fst (p : Meter α (S × T)) (hs : MeasurableSet s) :
    p.fst.cell s = p.cell (Prod.fst ⁻¹' s) :=
  p.cell_map hs

theorem cell_snd (p : Meter α (S × T)) {t : Set T} (ht : MeasurableSet t) :
    p.snd.cell t = p.cell (Prod.snd ⁻¹' t) :=
  p.cell_map ht

theorem ext_prod {p q : Meter α (S × T)} (hf : p.fst = q.fst) (hs : p.snd = q.snd) : p = q := by
  apply ext_of_generateFrom generateFrom_prod_cylinders
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · rw [← cell_fst _ ha, ← cell_fst _ ha, ← preimage_compl, ← cell_fst _ ha.compl,
      ← cell_fst _ ha.compl, hf]
    exact ⟨rfl, rfl⟩
  · rw [← cell_snd _ hb, ← cell_snd _ hb, ← preimage_compl, ← cell_snd _ hb.compl,
      ← cell_snd _ hb.compl, hs]
    exact ⟨rfl, rfl⟩

theorem joint_fst_snd (p : Meter α (S × T)) : p.fst.Joint p.snd := ⟨p, rfl, rfl⟩

@[simp] theorem prod_fst_snd (p : Meter α (S × T)) : p.fst.prod p.snd = p :=
  ext_prod p.joint_fst_snd.fst_prod p.joint_fst_snd.snd_prod

theorem prod_unique {m : Meter α S} {n : Meter α T} {p : Meter α (S × T)}
    (hf : p.fst = m) (hs : p.snd = n) : m.prod n = p := by
  rw [← hf, ← hs, prod_fst_snd]

theorem cell_rect (p : Meter α (S × T)) {t : Set T} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    p.cell (s ×ˢ t) = p.fst.cell s ⊓ p.snd.cell t := by
  rw [cell_fst _ hs, cell_snd _ ht, ← p.cell_inter (measurable_fst hs) (measurable_snd ht)]
  rfl

theorem Joint.cell_prod {m : Meter α S} {n : Meter α T} (h : m.Joint n) {t : Set T}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (m.prod n).cell (s ×ˢ t) = m.cell s ⊓ n.cell t := by
  rw [cell_rect _ hs ht, h.fst_prod, h.snd_prod]

end OAI.NumberTheory.Langlands.Meter
