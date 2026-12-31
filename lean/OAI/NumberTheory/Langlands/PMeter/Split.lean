module

public import OAI.NumberTheory.Langlands.PMeter.Cell
public import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Splitting and commutation for partial meters
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

open Meter (Binary)

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {m : PMeter α S} {n : PMeter α T} {x y : α}

theorem Splits.le (hx : m.Splits x) : x ≤ m.carrier :=
  (hx _ .univ).ge.trans (sup_le inf_le_right (inf_le_right.trans (m.cell_le _)))

theorem Splits.binary (hx : m.Splits x) {s} (hs : MeasurableSet s) :
    Binary (m.cell s) (m.cell sᶜ) x := hx s hs

theorem Splits.sup (hx : m.Splits x) (hy : m.Splits y) : m.Splits (x ⊔ y) :=
  fun _ hs => (hx.binary hs).sup (hy.binary hs)

private theorem Splits.tight (hx : m.Splits x) :
    (m.tight rfl).Splits ⟨x, bot_le, hx.le⟩ := (m.splits_tight ..).mpr hx

theorem Splits.inf (hx : m.Splits x) (hy : m.Splits y) : m.Splits (x ⊓ y) :=
  (m.splits_tight ..).mp (hx.tight.inf hy.tight)

theorem Splits.sup_inf_cell (hx : m.Splits x) (hy : m.Splits y) (s : Set S) :
    (x ⊔ y) ⊓ m.cell s = (x ⊓ m.cell s) ⊔ (y ⊓ m.cell s) :=
  congrArg RankIcc.val (hx.tight.sup_inf_cell hy.tight s)

theorem Splits.inf_cell_union (hx : m.Splits x) {s t} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    x ⊓ m.cell (s ∪ t) = (x ⊓ m.cell s) ⊔ (x ⊓ m.cell t) :=
  congrArg RankIcc.val (hx.tight.inf_cell_union hs ht)

theorem Splits.map (hx : m.Splits x) (f : S → T) (hf : Measurable f) : (m.map f hf).Splits x := by
  intro t ht
  rw [cell_map _ ht, cell_map _ ht.compl, preimage_compl]
  exact hx _ (hf ht)

@[simp] theorem splits_bot (m : PMeter α S) : m.Splits ⊥ :=
  fun _ _ => Binary.of_le_left bot_le

@[simp] theorem splits_cell (m : PMeter α S) (s) : m.Splits (m.cell s) :=
  (m.splits_tight ..).mp ((m.tight rfl).splits_cell s)

@[simp] theorem splits_carrier (m : PMeter α S) : m.Splits m.carrier := m.splits_cell _

open scoped RankMetric in
theorem isClosed_splits [MetricSpace α] [RankMetric α] (m : PMeter α S) :
    IsClosed {x | m.Splits x} := by
  unfold Splits
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_id.inf continuous_const).sup (continuous_id.inf continuous_const))
      continuous_id

open MeasurableSpace in
theorem splits_of_generateFrom {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (hx : x ≤ m.carrier) (base : ∀ s ∈ C, Binary (m.cell s) (m.cell sᶜ) x) : m.Splits x := by
  apply (m.splits_tight rfl ⟨x, bot_le, hx⟩).mp
  exact Meter.splits_of_generateFrom hC fun s hs => RankIcc.ext (base s hs)

theorem splits_prod_iff {p : PMeter α (S × T)} :
    p.Splits x ↔ p.fst.Splits x ∧ p.snd.Splits x := by
  refine ⟨fun h => ⟨h.map _ _, h.map _ _⟩, fun ⟨h, k⟩ => ?_⟩
  apply (p.splits_tight rfl ⟨x, bot_le, h.le.trans p.carrier_fst.le⟩).mp
  rw [Meter.splits_prod_iff, fst_tight, snd_tight, splits_tight, splits_tight]
  exact ⟨h, k⟩

theorem Splits.prod (h : m.Splits x) (k : n.Splits x) (hj : m.Joint n) :
    (m.prod n).Splits x := by
  rw [splits_prod_iff, hj.fst, hj.snd]
  exact ⟨h, k⟩

theorem Commute.carrier (h : m.Commute n) : m.carrier = n.carrier := h.1

theorem Commute.splits_cell (h : m.Commute n) (t) : m.Splits (n.cell t) := by
  by_cases ht : MeasurableSet t
  · exact h.2 t ht
  · rw [n.cell_not_meas ht]; exact m.splits_bot

theorem Commute.symm (h : m.Commute n) : n.Commute m :=
  (n.commute_tight ..).mp ((m.commute_tight h.carrier n rfl).mpr h).symm

variable {Ω : Type*} [MeasurableSpace Ω] {p : PMeter α Ω}

theorem Commute.map_left (h : m.Commute n) (f : S → Ω) (hf : Measurable f) :
    (m.map f hf).Commute n :=
  ⟨(carrier_map ..).trans h.carrier, fun t _ => (h.splits_cell t).map _ _⟩

theorem Commute.map_right (h : m.Commute n) (g : T → Ω) (hg : Measurable g) :
    m.Commute (n.map g hg) :=
  (h.symm.map_left _ _).symm

@[simp] theorem commute_self (m : PMeter α S) : m.Commute m :=
  ⟨rfl, fun s _ => m.splits_cell s⟩

theorem Joint.commute (h : m.Joint n) : m.Commute n := by
  obtain ⟨q, rfl, rfl⟩ := h
  exact (q.commute_self.map_left _ _).map_right _ _

theorem Joint.carrier (h : m.Joint n) : m.carrier = n.carrier := h.commute.carrier

theorem Joint.carrier_prod (h : m.Joint n) : (m.prod n).carrier = m.carrier := by
  rw [← carrier_fst, h.fst]

theorem Commute.prod_left (h : m.Commute p) (k : n.Commute p) (hj : m.Joint n) :
    (m.prod n).Commute p :=
  ⟨hj.carrier_prod.trans h.carrier,
    fun r _ => (h.splits_cell r).prod (k.splits_cell r) hj⟩

theorem Commute.prod_right (h : p.Commute m) (k : p.Commute n) (hj : m.Joint n) :
    p.Commute (m.prod n) :=
  (h.symm.prod_left k.symm hj).symm

section LE

variable {l : PMeter α S}

theorem inf_cell_of_le (h : l ≤ m) (s : Set S) :
    l.carrier ⊓ m.cell s = l.cell s := by
  by_cases hs : MeasurableSet s
  · rw [← l.cell_sup_compl hs]
    exact Binary.sup_inf_cancel (m.cell_disjoint_compl hs) (h s) (h sᶜ)
  · rw [m.cell_not_meas hs, l.cell_not_meas hs, inf_bot_eq]

theorem Splits.mono (hx : l.Splits x) (h : l ≤ m) : m.Splits x :=
  fun s hs => Binary.of_le ((hx s hs).ge.trans
    (sup_le_sup (inf_le_inf le_rfl (h s)) (inf_le_inf le_rfl (h sᶜ))))

theorem splits_iff_of_le (h : l ≤ m) : l.Splits x ↔ m.Splits x ∧ x ≤ l.carrier := by
  refine ⟨fun hx => ⟨hx.mono h, hx.le⟩, fun ⟨hx, hx'⟩ s hs => ?_⟩
  simp_rw [← inf_cell_of_le h, ← inf_assoc, inf_eq_left.mpr hx']
  exact hx s hs

theorem le_iff_carrier_le {k : PMeter α S} (hl : l ≤ m) (hk : k ≤ m) :
    l ≤ k ↔ l.carrier ≤ k.carrier := by
  refine ⟨carrier_le, fun h s => ?_⟩
  rw [← inf_cell_of_le hl, ← inf_cell_of_le hk]
  exact inf_le_inf h le_rfl

theorem eq_iff_carrier_eq {k : PMeter α S} (hl : l ≤ m) (hk : k ≤ m) :
    l = k ↔ l.carrier = k.carrier := by
  rw [le_antisymm_iff, le_iff_carrier_le hl hk, le_iff_carrier_le hk hl, ← le_antisymm_iff]

theorem eq_of_le (hl : l ≤ m) (h : l.carrier = m.carrier) : l = m :=
  (eq_iff_carrier_eq hl le_rfl).mpr h

end LE

end OAI.NumberTheory.Langlands.PMeter
