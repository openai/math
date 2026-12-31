module

public import OAI.NumberTheory.Langlands.PartialInterval
public import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Cell lemmas and monotone class for partial meters
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

open scoped symmDiff RankMetric

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable (m : PMeter α S) {s t : Set S}

theorem cell_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    Disjoint (m.cell s) (m.cell t) := by
  rw [disjoint_iff, ← m.cell_inter hs ht, disjoint_iff_inter_eq_empty.mp h, cell_empty]

theorem cell_disjoint_compl (hs : MeasurableSet s) :
    Disjoint (m.cell s) (m.cell sᶜ) :=
  m.cell_disjoint hs hs.compl disjoint_compl_right

theorem cell_sup_compl (hs : MeasurableSet s) :
    m.cell s ⊔ m.cell sᶜ = m.carrier := by
  rw [← m.cell_union hs hs.compl, union_compl_self, cell_univ]

theorem measureReal_apply (hs : MeasurableSet s) :
    m.measure.real s = rk (m.cell s) - rk (⊥ : α) := by
  rw [Measure.real, m.measure_apply hs, ENNReal.toReal_ofReal (sub_nonneg.mpr (rk_mono bot_le))]

theorem gap_cell (hs : MeasurableSet s) (ht : MeasurableSet t) :
    gap (m.cell s) (m.cell t) = m.measure.real (s \ t) := by
  simpa [gap_eq, RankIcc.rk_eq] using (m.tight rfl).gap_cell hs ht

theorem rdist_cell (hs : MeasurableSet s) (ht : MeasurableSet t) :
    rdist (m.cell s) (m.cell t) = m.measure.real (s ∆ t) :=
  (RankIcc.rdist_eq_val ..).symm.trans ((m.tight rfl).rdist_cell hs ht)

theorem cell_le_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    m.cell s ≤ m.cell t ↔ s ≤ᵐ[m.measure] t :=
  (m.tight rfl).cell_le_iff hs ht

theorem cell_eq_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    m.cell s = m.cell t ↔ s =ᵐ[m.measure] t :=
  RankIcc.val_injective.eq_iff.trans ((m.tight rfl).cell_eq_iff hs ht)

theorem cell_eq_bot_iff (hs : MeasurableSet s) :
    m.cell s = ⊥ ↔ m.measure s = 0 :=
  RankIcc.val_injective.eq_iff.trans ((m.tight rfl).cell_eq_bot_iff hs)

theorem cell_eq_carrier_iff (hs : MeasurableSet s) :
    m.cell s = m.carrier ↔ ∀ᵐ x ∂m.measure, x ∈ s :=
  RankIcc.val_injective.eq_iff.trans ((m.tight rfl).cell_eq_top_iff hs)

variable {m} {n : PMeter α S}

theorem le_of_cell (h : ∀ s, MeasurableSet s → m.cell s ≤ n.cell s) : m ≤ n := by
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · rw [m.cell_not_meas hs]; exact bot_le

theorem carrier_le (h : m ≤ n) : m.carrier ≤ n.carrier := h _

theorem measure_le (h : m ≤ n) : m.measure ≤ n.measure := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [m.measure_apply hs, n.measure_apply hs]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (rk_mono (h s)) le_rfl)

theorem map_mono (h : m ≤ n) (f : S → T) (hf : Measurable f) :
    m.map f hf ≤ n.map f hf := by
  refine le_of_cell fun s hs => ?_
  rw [cell_map _ hs, cell_map _ hs]
  exact h _

open MeasurableSpace

section

variable [MetricSpace α] [RankMetric α] (m)

theorem tendsto_cell_compl {ι : Type*} {l : Filter ι} {u : ι → Set S}
    (hu : ∀ i, MeasurableSet (u i)) (hs : MeasurableSet s)
    (h : Tendsto (fun i => m.cell (u i)) l (𝓝 (m.cell s))) :
    Tendsto (fun i => m.cell (u i)ᶜ) l (𝓝 (m.cell sᶜ)) := by
  have he := (RankIcc.isometry_val (show ⊥ ≤ m.carrier from bot_le)).isEmbedding
  exact he.tendsto_nhds_iff.mp ((m.tight rfl).tendsto_cell_compl hu hs
    (he.tendsto_nhds_iff.mpr h))

theorem tendsto_cell_iUnion {u : ℕ → Set S} (hu : ∀ i, MeasurableSet (u i)) (hm : Monotone u) :
    Tendsto (fun i => m.cell (u i)) atTop (𝓝 (m.cell (⋃ i, u i))) :=
  (RankIcc.isometry_val _).isEmbedding.tendsto_nhds_iff.mp ((m.tight rfl).tendsto_cell_iUnion hu hm)

/-- Pass a closed sublattice relation to all events. -/
theorem rel_of_generateFrom {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β] [MetricSpace β]
    [RankMetric β] (n : PMeter β S) {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (p : α → β → Prop) (hc : IsClosed {w : α × β | p w.1 w.2}) (bot : p ⊥ ⊥)
    (top : p m.carrier n.carrier) (sup : ∀ {a b c d}, p a c → p b d → p (a ⊔ b) (c ⊔ d))
    (inf : ∀ {a b c d}, p a c → p b d → p (a ⊓ b) (c ⊓ d))
    (base : ∀ s ∈ C, p (m.cell s) (n.cell s) ∧ p (m.cell sᶜ) (n.cell sᶜ))
    (s : Set S) : p (m.cell s) (n.cell s) := by
  by_cases hs : MeasurableSet s
  · refine (Meter.event_induction hC _ base ?_ ?_ ?_ ?_ s hs).1
    · simpa only [cell_empty, compl_empty, cell_univ] using And.intro bot top
    · intro s _ h
      simpa only [compl_compl] using h.symm
    · intro s t hs ht h k
      rw [m.cell_union hs ht, n.cell_union hs ht, compl_union, m.cell_inter hs.compl ht.compl,
        n.cell_inter hs.compl ht.compl]
      exact ⟨sup h.1 k.1, inf h.2 k.2⟩
    · intro u hu hm h
      have hm' := m.tendsto_cell_iUnion hu hm
      have hn' := n.tendsto_cell_iUnion hu hm
      constructor
      · exact hc.mem_of_tendsto (hm'.prodMk_nhds hn') (.of_forall fun i => (h i).1)
      · exact hc.mem_of_tendsto ((m.tendsto_cell_compl hu (.iUnion hu) hm').prodMk_nhds
          (n.tendsto_cell_compl hu (.iUnion hu) hn')) (.of_forall fun i => (h i).2)
  · rw [m.cell_not_meas hs, n.cell_not_meas hs]
    exact bot

end

theorem le_of_generateFrom {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (hc : m.carrier ≤ n.carrier)
    (h : ∀ s ∈ C, m.cell s ≤ n.cell s ∧ m.cell sᶜ ≤ n.cell sᶜ) :
    m ≤ n := by
  let := Ranked.metricSpace α
  exact m.rel_of_generateFrom n hC (· ≤ ·) (isClosed_le continuous_fst continuous_snd) le_rfl hc
    (fun h k => sup_le_sup h k) (fun h k => inf_le_inf h k) h

theorem cell_fst (p : PMeter α (S × T)) (hs : MeasurableSet s) :
    p.fst.cell s = p.cell (Prod.fst ⁻¹' s) := cell_map _ hs

theorem cell_snd (p : PMeter α (S × T)) {t : Set T} (ht : MeasurableSet t) :
    p.snd.cell t = p.cell (Prod.snd ⁻¹' t) := cell_map _ ht

variable {p q : PMeter α (S × T)}

theorem fst_le (h : p ≤ q) : p.fst ≤ q.fst := map_mono h _ _

theorem snd_le (h : p ≤ q) : p.snd ≤ q.snd := map_mono h _ _

theorem prod_le_prod (hf : p.fst ≤ q.fst) (hs : p.snd ≤ q.snd) : p ≤ q := by
  apply le_of_generateFrom Meter.generateFrom_prod_cylinders
  · simpa only [carrier_fst] using carrier_le hf
  · rintro _ (⟨s, h, rfl⟩ | ⟨t, h, rfl⟩)
    · rw [← preimage_compl, ← cell_fst _ h, ← cell_fst _ h, ← cell_fst _ h.compl,
        ← cell_fst _ h.compl]
      exact ⟨hf s, hf sᶜ⟩
    · rw [← preimage_compl, ← cell_snd _ h, ← cell_snd _ h, ← cell_snd _ h.compl,
        ← cell_snd _ h.compl]
      exact ⟨hs t, hs tᶜ⟩

theorem prod_le_iff : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd :=
  ⟨fun h => ⟨fst_le h, snd_le h⟩, fun h => prod_le_prod h.1 h.2⟩

theorem ext_prod (hf : p.fst = q.fst) (hs : p.snd = q.snd) : p = q :=
  le_antisymm (prod_le_prod hf.le hs.le) (prod_le_prod hf.ge hs.ge)

theorem joint_fst_snd (p : PMeter α (S × T)) : p.fst.Joint p.snd := ⟨p, rfl, rfl⟩

@[simp] theorem prod_fst_snd (p : PMeter α (S × T)) : p.fst.prod p.snd = p :=
  ext_prod p.joint_fst_snd.fst p.joint_fst_snd.snd

theorem prod_unique {n : PMeter α T} (hf : p.fst = m) (hs : p.snd = n) : m.prod n = p := by
  rw [← hf, ← hs, prod_fst_snd]

theorem cell_rect (p : PMeter α (S × T)) {t : Set T} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    p.cell (s ×ˢ t) = p.fst.cell s ⊓ p.snd.cell t := by
  rw [p.cell_fst hs, p.cell_snd ht]
  exact p.cell_inter (measurable_fst hs) (measurable_snd ht)

theorem Joint.cell_prod {n : PMeter α T} (h : m.Joint n) {t : Set T}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (m.prod n).cell (s ×ˢ t) = m.cell s ⊓ n.cell t := by
  rw [cell_rect _ hs ht, h.fst, h.snd]

end OAI.NumberTheory.Langlands.PMeter
