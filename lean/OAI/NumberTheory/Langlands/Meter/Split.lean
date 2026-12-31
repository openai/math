module

public import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Splitting cuts according to binary partitions. The split cuts form a closed lattice.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- Decomposition of x with respect to the blocks a, b. -/
def Binary (a b x : α) : Prop :=
  (x ⊓ a) ⊔ (x ⊓ b) = x

namespace Binary

variable {a b x y : α}

section
omit [BoundedOrder α] [Ranked α]

theorem symm (h : Binary a b x) : Binary b a x :=
  (sup_comm ..).trans h

theorem of_le (h : x ≤ (x ⊓ a) ⊔ (x ⊓ b)) : Binary a b x :=
  le_antisymm (sup_le inf_le_left inf_le_left) h

theorem of_le_left (h : x ≤ a) : Binary a b x :=
  of_le (le_sup_of_le_left (le_inf le_rfl h))

theorem of_le_right (h : x ≤ b) : Binary a b x := (of_le_left h).symm

theorem sup (hx : Binary a b x) (hy : Binary a b y) : Binary a b (x ⊔ y) := by
  refine of_le ?_
  conv_lhs => rw [← hx, ← hy]
  rw [sup_sup_sup_comm]
  exact sup_le_sup (le_inf (sup_le_sup inf_le_left inf_le_left)
    (sup_le inf_le_right inf_le_right))
    (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right))

end

/-- Projection/join recovers the left piece. -/
theorem sup_inf_cancel (hd : Disjoint a b) (hx : x ≤ a) (hy : y ≤ b) : (x ⊔ y) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ hx, (hd.symm.mono_left hy).eq_bot, sup_bot_eq]

theorem sup_inf (hx : Binary a b x) (hy : Binary a b y) (hd : Disjoint a b) :
    (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  conv_lhs => rw [← hx, ← hy, sup_sup_sup_comm]
  exact sup_inf_cancel hd (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

theorem projection (hx : Binary a b x) (hd : Disjoint a b) : (x ⊔ b) ⊓ a = x ⊓ a := by
  rw [hx.sup_inf (of_le_right le_rfl) hd, hd.symm.eq_bot, sup_bot_eq]

theorem iff_projection (hc : IsCompl a b) : Binary a b x ↔ (x ⊔ b) ⊓ a ≤ x := by
  refine ⟨fun h ↦ le_of_eq_of_le (h.projection hc.1) inf_le_left, fun h ↦ ?_⟩
  have h' : ((x ⊔ b) ⊓ a) ⊔ b = x ⊔ b := by
    rw [inf_sup_assoc_of_le _ le_sup_right, hc.sup_eq_top, inf_top_eq]
  refine of_le ?_
  calc
    x ≤ (((x ⊔ b) ⊓ a) ⊔ b) ⊓ x := le_inf (by rw [h']; exact le_sup_left) le_rfl
    _ = _ := sup_inf_assoc_of_le b h
    _ ≤ _ := sup_le_sup (le_inf h inf_le_right) (inf_comm ..).le

theorem inf (hx : Binary a b x) (hy : Binary a b y) (hc : IsCompl a b) :
    Binary a b (x ⊓ y) := by
  rw [iff_projection hc] at hx hy ⊢
  exact le_inf ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans hx)
    ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans hy)

/-- For a compatible second partition c,d. -/
theorem merge {c d : α} (hx : Binary a b x) (hy : Binary c d x) (hcd : IsCompl c d)
    (hb : Binary c d b) :
    Binary (a ⊔ c) (b ⊓ d) x := by
  suffices Binary (a ⊔ c) (b ⊓ d) (x ⊓ b) from
    hx ▸ (of_le_left (inf_le_right.trans le_sup_left)).sup this
  rw [← hy.inf hb hcd]
  exact (of_le_left (inf_le_right.trans le_sup_right)).sup
    (of_le_right (inf_le_inf inf_le_right le_rfl))

end Binary

variable {m : Meter α S} {x y : α}

theorem Splits.binary (hx : m.Splits x) {s} (hs : MeasurableSet s) :
    Binary (m.cell s) (m.cell sᶜ) x := hx s hs

theorem Splits.sup (hx : m.Splits x) (hy : m.Splits y) : m.Splits (x ⊔ y) :=
  fun _ hs ↦ (hx.binary hs).sup (hy.binary hs)

theorem Splits.inf (hx : m.Splits x) (hy : m.Splits y) : m.Splits (x ⊓ y) :=
  fun _ hs ↦ (hx.binary hs).inf (hy.binary hs) (m.cell_isCompl hs)

theorem Splits.sup_inf_cell (hx : m.Splits x) (hy : m.Splits y) (s : Set S) :
    (x ⊔ y) ⊓ m.cell s = (x ⊓ m.cell s) ⊔ (y ⊓ m.cell s) := by
  by_cases hs : MeasurableSet s
  · exact (hx.binary hs).sup_inf (hy.binary hs) (m.cell_isCompl hs).1
  · simp [m.cell_not_meas hs]

theorem Splits.map (hx : m.Splits x) (f : S → T) (hf : Measurable f) :
    (m.map f hf).Splits x := by
  intro t ht
  rw [cell_map _ ht, cell_map _ ht.compl, preimage_compl]
  exact hx _ (hf ht)

variable (m)

@[simp] theorem splits_bot : m.Splits ⊥ :=
  fun _ _ ↦ Binary.of_le_left bot_le

@[simp] theorem splits_top : m.Splits ⊤ := by
  intro s hs
  rw [top_inf_eq, top_inf_eq, (m.cell_isCompl hs).sup_eq_top]

@[simp] theorem splits_cell (s) : m.Splits (m.cell s) := by
  by_cases hs : MeasurableSet s
  · intro t ht
    rw [← cell_inter _ hs ht, ← cell_inter _ hs ht.compl,
      ← cell_union _ (hs.inter ht) (hs.inter ht.compl), ← inter_union_distrib_left,
      union_compl_self, inter_univ]
  · rw [m.cell_not_meas hs]
    exact m.splits_bot

open scoped RankMetric

theorem isClosed_splits [MetricSpace α] [RankMetric α] : IsClosed {x | m.Splits x} := by
  unfold Splits
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((continuous_id.inf continuous_const).sup (continuous_id.inf continuous_const))
      continuous_id

variable {m}

theorem splits_const (s : S) (x : α) : (const α s).Splits x := by
  classical
  intro t ht
  rw [cell_const _ _ ht, cell_const _ _ ht.compl]
  by_cases h : s ∈ t <;> simp [h]

/-- A split cut distributes against cell unions. -/
theorem Splits.inf_cell_union (hx : m.Splits x) {s t} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    x ⊓ m.cell (s ∪ t) = (x ⊓ m.cell s) ⊔ (x ⊓ m.cell t) := by
  have hy := hx.inf (m.splits_cell (s ∪ t))
  apply le_antisymm
  · nth_rw 1 [← hy s hs]
    refine sup_le_sup (inf_le_inf inf_le_left le_rfl) ?_
    rw [inf_assoc, ← cell_inter _ (hs.union ht) hs.compl]
    exact inf_le_inf le_rfl (m.cell_mono ((hs.union ht).inter hs.compl) ht
      (fun _ h ↦ h.1.resolve_left h.2))
  · rw [cell_union _ hs ht]
    exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)

open MeasurableSpace Filter

theorem splits_of_generateFrom {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (base : ∀ s ∈ C, Binary (m.cell s) (m.cell sᶜ) x) : m.Splits x := by
  refine event_induction hC (fun s ↦ Binary (m.cell s) (m.cell sᶜ) x) base ?_ ?_ ?_ ?_
  · simpa using (Binary.of_le_right (a := (⊥ : α)) (x := x) le_top)
  · intro s _ h; simpa using h.symm
  · intro s t hs ht h k
    rw [cell_union _ hs ht, compl_union, cell_inter _ hs.compl ht.compl]
    exact h.merge k (m.cell_isCompl ht) ((m.splits_cell _).binary ht)
  · intro u hu hm h
    let := Ranked.metricSpace α
    have h₁ := m.tendsto_cell_iUnion hu hm
    have h₂ := m.tendsto_cell_compl hu (.iUnion hu) h₁
    have hh := ((tendsto_const_nhds (x := x)).inf_nhds h₁).sup_nhds
      ((tendsto_const_nhds (x := x)).inf_nhds h₂)
    exact tendsto_nhds_unique (hh.congr h) tendsto_const_nhds

theorem splits_prod_iff {p : Meter α (S × T)} :
    p.Splits x ↔ p.fst.Splits x ∧ p.snd.Splits x := by
  refine ⟨fun h ↦ ⟨h.map _ _, h.map _ _⟩, fun ⟨h,k⟩ ↦ ?_⟩
  apply splits_of_generateFrom generateFrom_prod_cylinders
  rintro _ (⟨s,hs,rfl⟩ | ⟨t,ht,rfl⟩)
  · rw [← preimage_compl, ← cell_fst _ hs, ← cell_fst _ hs.compl]
    exact h.binary hs
  · rw [← preimage_compl, ← cell_snd _ ht, ← cell_snd _ ht.compl]
    exact k.binary ht

theorem Splits.prod {n : Meter α T} (h : m.Splits x) (k : n.Splits x) (hj : m.Joint n) :
    (m.prod n).Splits x := by
  rw [splits_prod_iff, hj.fst_prod, hj.snd_prod]
  exact ⟨h,k⟩

variable {Ω : Type*} [MeasurableSpace Ω] {n : Meter α T} {p : Meter α Ω}

theorem Commute.splits_cell (h : m.Commute n) (t) : m.Splits (n.cell t) := by
  by_cases ht : MeasurableSet t
  · exact h _ ht
  · rw [n.cell_not_meas ht]
    exact m.splits_bot

theorem Commute.symm (h : m.Commute n) : n.Commute m := by
  intro s _ t ht
  calc
    _ = ((n.cell t) ⊓ m.cell s) ⊔ ((n.cell tᶜ) ⊓ m.cell s) := by rw [inf_comm, inf_comm (m.cell s)]
    _ = (n.cell t ⊔ n.cell tᶜ) ⊓ m.cell s :=
      ((h _ ht).sup_inf_cell (h _ ht.compl) _).symm
    _ = _ := by rw [(n.cell_isCompl ht).sup_eq_top, top_inf_eq]

theorem Commute.map_left (h : m.Commute n) (f : S → Ω) (hf : Measurable f) :
    (m.map f hf).Commute n :=
  fun t ht ↦ (h t ht).map _ _

theorem Commute.map_right (h : m.Commute n) (g : T → Ω) (hg : Measurable g) :
    m.Commute (n.map g hg) :=
  (h.symm.map_left _ _).symm

@[simp] theorem commute_self (m : Meter α S) : m.Commute m :=
  fun s _ ↦ m.splits_cell s

theorem Joint.commute (h : m.Joint n) : m.Commute n := by
  obtain ⟨q, rfl, rfl⟩ := h
  exact (q.commute_self.map_left _ _).map_right _ _

theorem Commute.prod_left (h : m.Commute p) (k : n.Commute p) (hj : m.Joint n) :
    (m.prod n).Commute p :=
  fun r hr ↦ (h r hr).prod (k r hr) hj

theorem Commute.prod_right (h : p.Commute m) (k : p.Commute n) (hj : m.Joint n) :
    p.Commute (m.prod n) :=
  (h.symm.prod_left k.symm hj).symm

@[simp] theorem const_commute (s : S) (n : Meter α T) : (const α s).Commute n :=
  fun _ _ ↦ splits_const _ _

@[simp] theorem commute_const (m : Meter α S) (t : T) : m.Commute (const α t) :=
  (const_commute _ _).symm

theorem commute_of_generateFrom {C : Set (Set S)} {D : Set (Set T)}
    (hC : generateFrom C = ‹MeasurableSpace S›)
    (hD : generateFrom D = ‹MeasurableSpace T›)
    (h : ∀ s ∈ C, ∀ t ∈ D, Binary (m.cell s) (m.cell sᶜ) (n.cell t) ∧
      Binary (m.cell s) (m.cell sᶜ) (n.cell tᶜ)) : m.Commute n := by
  let := Ranked.metricSpace α
  refine fun t _ ↦ n.all_cell_of_generateFrom hD m.Splits m.isClosed_splits
    m.splits_bot m.splits_top Splits.sup Splits.inf ?_ t
  exact fun t ht ↦ ⟨splits_of_generateFrom hC fun s hs ↦ (h s hs t ht).1,
    splits_of_generateFrom hC fun s hs ↦ (h s hs t ht).2⟩

end OAI.NumberTheory.Langlands.Meter
