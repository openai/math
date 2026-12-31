module

public import OAI.NumberTheory.Langlands.PMeter.PartialBasic
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.Meter.Basic

/-!
# Partial meters correspond to meters in the interval of the carrier

Use `m.tight h` for carrier equation h; conversely `m.loose`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

abbrev _root_.OAI.NumberTheory.Langlands.RankIic {L : Type*} [Preorder L] [OrderBot L] (x : L) :=
  RankIcc (show ⊥ ≤ x from bot_le)

theorem cell_mono (m : PMeter α S) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ⊆ t) : m.cell s ≤ m.cell t :=
  inf_eq_left.mp ((m.cell_inter hs ht).symm.trans (congrArg _ (inter_eq_self_of_subset_left h)))

theorem cell_le (m : PMeter α S) (s : Set S) : m.cell s ≤ m.carrier := by
  by_cases h : MeasurableSet s
  · exact m.cell_mono h .univ (subset_univ _)
  · rw [m.cell_not_meas h]; exact bot_le

variable {x : α}

def tight (m : PMeter α S) (h : m.carrier = x) : Meter (RankIic x) S where
  cell s := ⟨m.cell s, bot_le, (m.cell_le s).trans h.le⟩
  measure := m.measure
  cell_univ := RankIcc.ext h
  cell_empty := RankIcc.ext m.cell_empty
  cell_inter hs ht := RankIcc.ext (m.cell_inter hs ht)
  cell_union hs ht := RankIcc.ext (m.cell_union hs ht)
  cell_not_meas hs := RankIcc.ext (m.cell_not_meas hs)
  measure_apply hs := by simpa [RankIcc.rk_eq] using m.measure_apply hs

def _root_.OAI.NumberTheory.Langlands.Meter.loose (m : Meter (RankIic x) S) : PMeter α S where
  cell s := (m.cell s).val
  measure := m.measure
  cell_empty := congrArg RankIcc.val m.cell_empty
  cell_inter hs ht := congrArg RankIcc.val (m.cell_inter hs ht)
  cell_union hs ht := congrArg RankIcc.val (m.cell_union hs ht)
  cell_not_meas hs := congrArg RankIcc.val (m.cell_not_meas hs)
  measure_apply hs := by simpa [RankIcc.rk_eq] using m.measure_apply hs

variable (m : PMeter α S) (h : m.carrier = x)

@[simp] theorem val_cell_tight (s : Set S) : ((m.tight h).cell s).val = m.cell s := rfl

@[simp] theorem measure_tight : (m.tight h).measure = m.measure := rfl

@[simp] theorem law_tight : (m.tight h).law = m.law := rfl

@[simp] theorem loose_tight : (m.tight h).loose = m := rfl

@[simp] theorem splits_tight (y : RankIic x) : (m.tight h).Splits y ↔ m.Splits y.val :=
  forall_congr' fun _ => forall_congr' fun _ => RankIcc.val_injective.eq_iff.symm

@[simp] theorem commute_tight (n : PMeter α T) (hn : n.carrier = x) :
    (m.tight h).Commute (n.tight hn) ↔ m.Commute n := by
  simp [Meter.Commute, Commute, h, hn]

theorem map_tight (f : S → T) (hf : Measurable f) :
    (m.tight h).map f hf = (m.map f hf).tight ((m.carrier_map ..).trans h) := by
  refine Meter.ext fun s hs => RankIcc.ext ?_
  rw [Meter.cell_map _ hs, val_cell_tight, val_cell_tight, cell_map _ hs]

end OAI.NumberTheory.Langlands.PMeter

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {x : α} (m : Meter (RankIic x) S)

@[simp] theorem cell_loose (s : Set S) : m.loose.cell s = (m.cell s).val := rfl

@[simp] theorem carrier_loose : m.loose.carrier = x := congrArg RankIcc.val m.cell_univ

@[simp] theorem measure_loose : m.loose.measure = m.measure := rfl

@[simp] theorem law_loose : m.loose.law = m.law := rfl

@[simp] theorem tight_loose : m.loose.tight m.carrier_loose = m := rfl

theorem loose_injective : Function.Injective (loose (x := x) (S := S)) := by
  intro a b h
  exact ext fun s _ => RankIcc.ext (congrFun (congrArg PMeter.cell h) s)

theorem loose_map (f : S → T) (hf : Measurable f) :
    (m.map f hf).loose = m.loose.map f hf :=
  congrArg loose (m.loose.map_tight m.carrier_loose f hf)

theorem loose_fst (p : Meter (RankIic x) (S × T)) : p.fst.loose = p.loose.fst :=
  loose_map ..

theorem loose_snd (p : Meter (RankIic x) (S × T)) : p.snd.loose = p.loose.snd :=
  loose_map ..

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {x : α} (p : PMeter α (S × T)) (h : p.carrier = x)

theorem fst_tight :
    (p.tight h).fst = p.fst.tight (p.carrier_fst.trans h) := map_tight ..

theorem snd_tight :
    (p.tight h).snd = p.snd.tight (p.carrier_snd.trans h) := map_tight ..

@[simp] theorem joint_tight (m : PMeter α S) (n : PMeter α T)
    (hm : m.carrier = x) (hn : n.carrier = x) :
    (m.tight hm).Joint (n.tight hn) ↔ m.Joint n := by
  constructor
  · rintro ⟨q, hf, hs⟩
    exact ⟨q.loose, by rw [← Meter.loose_fst, hf, loose_tight],
      by rw [← Meter.loose_snd, hs, loose_tight]⟩
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨q.tight (q.carrier_fst.symm.trans hm), fst_tight .., snd_tight ..⟩

end OAI.NumberTheory.Langlands.PMeter
