module

public import OAI.NumberTheory.Langlands.PMeter.Split
public import OAI.NumberTheory.Langlands.PMeter.Image
public import OAI.NumberTheory.Langlands.Full

/-!
# Restriction, trim of full and partial meters
-/

@[expose] public section

noncomputable section

/-!
## Constructing partial meters

Substitute continuity for measure data, or map under a continuous
function respecting joins and meets of cells.
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

theorem make [MetricSpace α] [RankMetric α] (c : Set S → α) (he : c ∅ = ⊥)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∩ t) = c s ⊓ c t)
    (hu : ∀ {s t}, MeasurableSet s → MeasurableSet t → c (s ∪ t) = c s ⊔ c t)
    (hcont : ∀ {s : ℕ → Set S}, (∀ i, MeasurableSet (s i)) → Monotone s →
      Tendsto (fun i => c (s i)) atTop (𝓝 (c (⋃ i, s i)))) :
    ∃ m : PMeter α S, ∀ s, MeasurableSet s → m.cell s = c s := by
  let g (x : α) := ENNReal.ofReal (rk x - rk (⊥ : α))
  have hg : Continuous g := ENNReal.continuous_ofReal.comp (continuous_rk.sub continuous_const)
  have he' : g (c ∅) = 0 := by simp [he, g]
  refine ⟨ofCell c (Measure.ofMeasurable (fun s _ => g (c s)) he' ?_) he hi hu
    (fun hs => Measure.ofMeasurable_apply _ hs), fun _ hs => cell_ofCell hs⟩
  intro f hf hd
  let s (i : ℕ) := ⋃ j < i, f j
  have hs (i) : MeasurableSet (s i) := .iUnion fun _ => .iUnion fun _ => hf _
  have hsm : Monotone s :=
    fun _ _ h => biUnion_subset_biUnion_left (fun _ hj => le_trans hj h)
  have hsu : (⋃ i, s i) = ⋃ i, f i := by
    ext
    simp_rw [s, mem_iUnion]
    exact ⟨fun ⟨_, i, _, h⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨_, i, Nat.lt_succ_self i, h⟩⟩
  rw [← hsu]
  refine tendsto_nhds_unique ?_ ENNReal.summable.hasSum.tendsto_sum_nat
  refine ((hg.tendsto _).comp (hcont hs hsm)).congr fun i => ?_
  change g (c (s i)) = ∑ j ∈ Finset.range i, g (c (f j))
  induction i with
  | zero => simp [s, he']
  | succ i ih =>
    have hd' : Disjoint (s i) (f i) := disjoint_iUnion_left.mpr fun j =>
      disjoint_iUnion_left.mpr fun hj => hd hj.ne
    have hr := rk_sup_add_rk_inf (c (s i)) (c (f i))
    rw [← hi (hs i) (hf i), disjoint_iff_inter_eq_empty.mp hd', he] at hr
    have hpos (x : α) := sub_nonneg.mpr (rk_mono (bot_le (a := x)))
    rw [Finset.sum_range_succ, ← ih, show s (i+1) = s i ∪ f i from biUnion_lt_succ ..,
      hu (hs i) (hf i)]
    unfold g
    rw [← ENNReal.ofReal_add (hpos _) (hpos _)]
    congr 1
    linarith

variable {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]

theorem image_of_continuous [MetricSpace α] [RankMetric α] [MetricSpace β] [RankMetric β]
    (m : PMeter α S) {f : α → β} (hf : Continuous f) (hb : f ⊥ = ⊥)
    (hi : ∀ {s t}, MeasurableSet s → MeasurableSet t →
      f (m.cell (s ∩ t)) = f (m.cell s) ⊓ f (m.cell t))
    (hu : ∀ {s t}, MeasurableSet s → MeasurableSet t →
      f (m.cell (s ∪ t)) = f (m.cell s) ⊔ f (m.cell t)) :
    m.Image f := by
  obtain ⟨n, hn⟩ := make (fun s => f (m.cell s)) (by simp [hb]) hi hu
    (fun hs hm => (hf.tendsto _).comp (m.tendsto_cell_iUnion hs hm))
  refine ⟨n, fun s => ?_⟩
  by_cases hs : MeasurableSet s
  · exact hn s hs
  · rw [m.cell_not_meas hs, n.cell_not_meas hs, hb]

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Restrict a partial meter to a split cut
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {m n : PMeter α S} {x y : α}

/-- Restrict to a split cut (junk otherwise). -/
def restrict (m : PMeter α S) (x : α) : PMeter α S :=
  m.image (x ⊓ ·)

namespace Splits

open scoped RankMetric in
theorem image_inf (hx : m.Splits x) : m.Image (x ⊓ ·) := by
  let := Ranked.metricSpace α
  apply m.image_of_continuous (f := (x ⊓ ·)) (continuous_const.inf continuous_id) (inf_bot_eq _)
  · intro s t hs ht
    rw [m.cell_inter hs ht]
    exact (by rw [inf_inf_inf_comm, inf_idem] :
      x ⊓ m.cell s ⊓ (x ⊓ m.cell t) = _).symm
  · exact fun hs ht => hx.inf_cell_union hs ht

theorem cell_restrict (hx : m.Splits x) (s) :
    (m.restrict x).cell s = x ⊓ m.cell s := hx.image_inf.cell s

theorem carrier_restrict (hx : m.Splits x) :
    (m.restrict x).carrier = x := (hx.cell_restrict _).trans (inf_eq_left.mpr hx.le)

theorem restrict_le (hx : m.Splits x) : m.restrict x ≤ m :=
  fun s => (hx.cell_restrict s).le.trans inf_le_right

theorem le_restrict (hx : m.Splits x) :
    n ≤ m.restrict x ↔ n ≤ m ∧ n.carrier ≤ x :=
  ⟨fun h => ⟨h.trans hx.restrict_le, (carrier_le h).trans hx.carrier_restrict.le⟩,
    fun ⟨h, k⟩ => (le_iff_carrier_le h hx.restrict_le).mpr (k.trans hx.carrier_restrict.ge)⟩

theorem restrict_mono (hx : m.Splits x) (hy : m.Splits y) (h : x ≤ y) :
    m.restrict x ≤ m.restrict y :=
  hy.le_restrict.mpr ⟨hx.restrict_le, hx.carrier_restrict.le.trans h⟩

theorem splits_restrict (hx : m.Splits x) :
    (m.restrict x).Splits y ↔ m.Splits y ∧ y ≤ x := by
  rw [splits_iff_of_le hx.restrict_le, hx.carrier_restrict]

theorem restrict_of_le (hx : n.Splits x) (h : n ≤ m) :
    n.restrict x = m.restrict x :=
  (eq_iff_carrier_eq (hx.restrict_le.trans h) (hx.mono h).restrict_le).mpr
    (hx.carrier_restrict.trans (hx.mono h).carrier_restrict.symm)

theorem restrict_map (hx : m.Splits x) (f : S → T) (hf : Measurable f) :
    (m.map f hf).restrict x = (m.restrict x).map f hf := by
  apply ext
  intro s hs
  rw [(hx.map _ _).cell_restrict, cell_map _ hs, cell_map _ hs, hx.cell_restrict]

theorem fst_restrict {p : PMeter α (S × T)} (hx : p.Splits x) :
    (p.restrict x).fst = p.fst.restrict x := (hx.restrict_map ..).symm

theorem snd_restrict {p : PMeter α (S × T)} (hx : p.Splits x) :
    (p.restrict x).snd = p.snd.restrict x := (hx.restrict_map ..).symm

end Splits

@[simp] theorem restrict_carrier (m : PMeter α S) : m.restrict m.carrier = m :=
  eq_of_le m.splits_carrier.restrict_le m.splits_carrier.carrier_restrict

theorem restrict_eq_of_le (h : n ≤ m) : m.restrict n.carrier = n := by
  rw [← n.splits_carrier.restrict_of_le h, restrict_carrier]

theorem measure_restrict_cell (m : PMeter α S) {s} (hs : MeasurableSet s) :
    (m.restrict (m.cell s)).measure = m.measure.restrict s := by
  apply Measure.ext
  intro t ht
  rw [measure_apply _ ht, Measure.restrict_apply ht, measure_apply _ (ht.inter hs),
    (m.splits_cell s).cell_restrict, m.cell_inter ht hs, inf_comm]

theorem Commute.restrict {n : PMeter α T} (h : m.Commute n)
    (hx : m.Splits x) (hx' : n.Splits x) :
    (m.restrict x).Commute (n.restrict x) := by
  refine ⟨hx.carrier_restrict.trans hx'.carrier_restrict.symm, fun s _ => ?_⟩
  rw [hx'.cell_restrict, hx.splits_restrict]
  exact ⟨hx.inf (h.splits_cell s), inf_le_left⟩

theorem Joint.restrict {n : PMeter α T} (h : m.Joint n)
    (hx : m.Splits x) (hx' : n.Splits x) :
    (m.restrict x).Joint (n.restrict x) :=
  ⟨(m.prod n).restrict x, by rw [(hx.prod hx' h).fst_restrict, h.fst],
    by rw [(hx.prod hx' h).snd_restrict, h.snd]⟩

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Trim meter indexed on interval after restricting
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def trim (m : PMeter α S) (x : α) (h : m.Splits x) : Meter (RankIic x) S :=
  (m.restrict x).tight h.carrier_restrict

@[simp] theorem val_cell_trim (m : PMeter α S) (x : α) (h : m.Splits x) (s) :
    ((m.trim x h).cell s).val = x ⊓ m.cell s :=
  h.cell_restrict s

@[simp] theorem loose_trim (m : PMeter α S) (x : α) (h : m.Splits x) :
    (m.trim x h).loose = m.restrict x := rfl

end OAI.NumberTheory.Langlands.PMeter

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

def trim (m : Meter α S) (x : α) (h : m.Splits x) : Meter (RankIic x) S :=
  m.toPMeter.trim x h

@[simp] theorem val_cell_trim (m : Meter α S) (x : α) (h : m.Splits x) (s) :
    ((m.trim x h).cell s).val = x ⊓ m.cell s :=
  m.toPMeter.val_cell_trim x h s

theorem loose_trim (m : Meter α S) (x : α) (h : m.Splits x) :
    (m.trim x h).loose = m.toPMeter.restrict x := rfl

variable {m : Meter α S} {n : Meter α T} {x : α}

theorem Commute.trim (h : m.Commute n) (hx : m.Splits x) (hy : n.Splits x) :
    (m.trim x hx).Commute (n.trim x hy) := by
  unfold Meter.trim PMeter.trim
  rw [PMeter.commute_tight]
  exact (((commute_toPMeter ..).mpr h).restrict hx hy)

theorem Joint.trim (h : m.Joint n) (hx : m.Splits x) (hy : n.Splits x) :
    (m.trim x hx).Joint (n.trim x hy) := by
  unfold Meter.trim PMeter.trim
  rw [PMeter.joint_tight]
  exact (((joint_toPMeter ..).mpr h).restrict hx hy)

@[simp] theorem splits_trim (h : m.Splits x) (y : RankIic x) :
    (m.trim x h).Splits y ↔ m.Splits y.val := by
  have hx : m.toPMeter.Splits x := h
  erw [trim, PMeter.trim, PMeter.splits_tight, hx.splits_restrict, splits_toPMeter,
    and_iff_left y.upper]

theorem map_trim (hx : m.Splits x) (f : S → T) (hf : Measurable f) :
    (m.trim x hx).map f hf = (m.map f hf).trim x (hx.map f hf) := by
  refine ext fun s hs => RankIcc.ext ?_
  rw [cell_map _ hs, val_cell_trim, val_cell_trim, cell_map _ hs]

theorem fst_trim {p : Meter α (S × T)} (hx : p.Splits x) :
    (p.trim x hx).fst = p.fst.trim x (hx.map _ _) := map_trim ..

theorem snd_trim {p : Meter α (S × T)} (hx : p.Splits x) :
    (p.trim x hx).snd = p.snd.trim x (hx.map _ _) := map_trim ..

theorem measure_trim_le (hx : m.Splits x) : (m.trim x hx).measure ≤ m.measure := by
  have hx : m.toPMeter.Splits x := hx
  exact PMeter.measure_le hx.restrict_le

theorem measure_trim_cell {s} (hs : MeasurableSet s) :
    (m.trim _ (m.splits_cell s)).measure = m.measure.restrict s :=
  m.toPMeter.measure_restrict_cell hs

end OAI.NumberTheory.Langlands.Meter

end
