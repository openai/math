module

public import OAI.NumberTheory.Langlands.PMeter.Read
public import OAI.NumberTheory.Langlands.RankMono.RankMono

/-!
# Image operations including strict specialization
-/

@[expose] public section

noncomputable section

/-!
## Image operations when images exist
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    [Lattice β] [BoundedOrder β] [Ranked β]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {m : PMeter α S} {n : PMeter α T} {f : α → β}

theorem image_unique {p : PMeter β S} (h : ∀ s, p.cell s = f (m.cell s)) : m.image f = p :=
  have hi : m.Image f := ⟨p,h⟩
  ext fun s _ => (hi.cell s).trans (h s).symm

namespace Image

theorem bot (h : m.Image f) : f ⊥ = ⊥ := by rw [← m.cell_empty, ← h.cell, cell_empty]

theorem map (h : m.Image f) (g : S → T) (hg : Measurable g) :
    (m.map g hg).Image f := by
  refine ⟨(m.image f).map g hg, fun t => ?_⟩
  by_cases ht : MeasurableSet t
  · rw [cell_map _ ht, cell_map _ ht, h.cell]
  · rw [cell_not_meas _ ht, cell_not_meas _ ht, h.bot]

theorem image_map (h : m.Image f) (g : S → T) (hg : Measurable g) :
    (m.map g hg).image f = (m.image f).map g hg := by
  refine ext fun t ht => ?_
  rw [(h.map _ _).cell, cell_map _ ht, cell_map _ ht, h.cell]

theorem mono {n : PMeter α S} (hm : m.Image f) (hn : n.Image f)
    (hf : Monotone f) (h : m ≤ n) : m.image f ≤ n.image f := by
  intro s
  rw [hm.cell, hn.cell]
  exact hf (h s)

variable {p : PMeter α (S × T)}

theorem fst (h : p.Image f) : p.fst.Image f := h.map _ _

theorem snd (h : p.Image f) : p.snd.Image f := h.map _ _

theorem fst_image (h : p.Image f) : (p.image f).fst = p.fst.image f :=
  (h.image_map ..).symm

theorem snd_image (h : p.Image f) : (p.image f).snd = p.snd.image f :=
  (h.image_map ..).symm

variable {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]

theorem comp (h : m.Image f) {g : β → γ} (hg : (m.image f).Image g) : m.Image (g ∘ f) :=
  ⟨_, fun s => (hg.cell s).trans (congrArg _ (h.cell s))⟩

theorem image_comp (h : m.Image f) {g : β → γ} (hg : (m.image f).Image g) :
    m.image (g ∘ f) = (m.image f).image g :=
  image_unique fun s => (hg.cell s).trans (congrArg _ (h.cell s))

end Image

theorem Read.image {g : S → T} (h : m.Read n g) (hf : Monotone f)
    (hm : m.Image f) (hn : n.Image f) :
    (m.image f).Read (n.image f) g :=
  ⟨h.measurable, (hm.image_map _ _).ge.trans ((hm.map _ _).mono hn hf h.map_le)⟩

theorem Fits.image (h : m.Fits n) (hf : Monotone f)
    (hp : (m.pair n).Image f) (hn : n.Image f) :
    (m.image f).Fits (n.image f) :=
  ⟨_, by rw [hp.fst_image, h.fst], hp.snd_image.le.trans (hp.snd.mono hn hf h.snd)⟩

theorem Fits.image_pair (h : m.Fits n) (hf : Monotone f)
    (hp : (m.pair n).Image f) (hn : n.Image f) :
    (m.pair n).image f = (m.image f).pair (n.image f) :=
  (pair_unique (by rw [hp.fst_image, h.fst])
    (hp.snd_image.le.trans (hp.snd.mono hn hf h.snd))).symm

theorem Joint.image (h : m.Joint n) (hp : (m.prod n).Image f) :
    (m.image f).Joint (n.image f) :=
  ⟨(m.prod n).image f, by rw [hp.fst_image, h.fst], by rw [hp.snd_image, h.snd]⟩

theorem Joint.image_prod (h : m.Joint n) (hp : (m.prod n).Image f) :
    (m.prod n).image f = (m.image f).prod (n.image f) :=
  (prod_unique (by rw [hp.fst_image, h.fst]) (by rw [hp.snd_image, h.snd])).symm

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Pushing partial meters
-/

section

open Set MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    [Lattice β] [BoundedOrder β] [Ranked β]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable (m : PMeter α S) (f : RankHom α β)

def push : PMeter β S where
  cell s := f (m.cell s)
  measure := ENNReal.ofReal f.scale • m.measure
  cell_empty := by rw [cell_empty, map_bot]
  cell_inter hs ht := by rw [m.cell_inter hs ht, map_inf]
  cell_union hs ht := by rw [m.cell_union hs ht, map_sup]
  cell_not_meas hs := by rw [m.cell_not_meas hs, map_bot]
  measure_apply hs := by
    rw [Measure.smul_apply, smul_eq_mul, m.measure_apply hs, ← map_bot f.toBoundedLatticeHom,
      RankHom.rk_apply, RankHom.rk_apply, ← mul_sub, ENNReal.ofReal_mul f.scale_nonneg]

@[simp] theorem cell_push (s : Set S) : (m.push f).cell s = f (m.cell s) := rfl

@[simp] theorem carrier_push : (m.push f).carrier = f m.carrier := rfl

@[simp] theorem measure_push : (m.push f).measure = ENNReal.ofReal f.scale • m.measure := rfl

theorem law_push (hf : 0 < f.scale) : (m.push f).law = m.law := by
  refine law_eq_of_smul hf fun {_} _ => ?_
  rw [cell_push, ← map_bot f.toBoundedLatticeHom, RankHom.rk_apply, RankHom.rk_apply, mul_sub]

theorem image_rankHom : m.Image f := ⟨m.push f, fun _ => rfl⟩

theorem image_eq_push : m.image f = m.push f := image_unique fun _ => rfl

@[simp] theorem push_id : m.push (RankHom.id α) = m := ext fun _ _ => rfl

theorem push_push {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ] (g : RankHom β γ) :
    (m.push f).push g = m.push (g.comp f) := ext fun _ _ => rfl

theorem push_map (g : S → T) (hg : Measurable g) :
    (m.map g hg).push f = (m.push f).map g hg := by
  rw [← image_eq_push, ← image_eq_push, (m.image_rankHom f).image_map]

theorem fst_push (p : PMeter α (S × T)) : (p.push f).fst = p.fst.push f :=
  (push_map ..).symm

theorem snd_push (p : PMeter α (S × T)) : (p.push f).snd = p.snd.push f :=
  (push_map ..).symm

variable {m} {n : PMeter α T}

theorem push_mono {n : PMeter α S} (h : m ≤ n) : m.push f ≤ n.push f :=
  fun s => f.monotone (h s)

theorem Read.push {g : S → T} (h : m.Read n g) : (m.push f).Read (n.push f) g :=
  ⟨h.measurable, (push_map ..).ge.trans (push_mono f h.map_le)⟩

theorem Splits.push {x : α} (h : m.Splits x) : (m.push f).Splits (f x) := by
  intro s hs
  rw [cell_push, cell_push, ← map_inf, ← map_inf, ← map_sup, h s hs]

theorem Commute.push (h : m.Commute n) : (m.push f).Commute (n.push f) :=
  ⟨congrArg f h.carrier, fun s _ => (h.splits_cell s).push f⟩

theorem Joint.push (h : m.Joint n) : (m.push f).Joint (n.push f) := by
  rw [← image_eq_push, ← image_eq_push]
  exact h.image (image_rankHom ..)

theorem Joint.push_prod (h : m.Joint n) :
    (m.prod n).push f = (m.push f).prod (n.push f) := by
  rw [← image_eq_push, ← image_eq_push, ← image_eq_push]
  exact h.image_prod (image_rankHom ..)

theorem Fits.push (h : m.Fits n) : (m.push f).Fits (n.push f) := by
  rw [← image_eq_push, ← image_eq_push]
  exact h.image f.monotone (image_rankHom ..) (image_rankHom ..)

theorem Fits.push_pair (h : m.Fits n) :
    (m.pair n).push f = (m.push f).pair (n.push f) := by
  rw [← image_eq_push, ← image_eq_push, ← image_eq_push]
  exact h.image_pair f.monotone (image_rankHom ..) (image_rankHom ..)

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Strict partitions for rank-scaling monotone maps
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.RankMono

open Meter (Binary)

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    [Lattice β] [BoundedOrder β] [Ranked β]

variable (f : RankMono α β) {a b x : α}

theorem map_sup_iff :
    f (a ⊔ b) = f a ⊔ f b ↔ f (a ⊓ b) = f a ⊓ f b := by
  have h : rk (f (a ⊔ b)) + rk (f (a ⊓ b)) = rk (f a ⊔ f b) + rk (f a ⊓ f b) := by
    rw [rk_sup_add_rk_inf]
    simp_rw [rk_apply]
    rw [← mul_add, rk_sup_add_rk_inf, mul_add]
  constructor
  · intro e
    apply eq_of_le_of_rk_ge (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right))
    rw [e] at h
    exact (add_left_cancel h).ge
  · intro e
    symm
    apply eq_of_le_of_rk_ge (sup_le (f.monotone le_sup_left) (f.monotone le_sup_right))
    rw [e] at h
    exact (add_right_cancel h).le

theorem map_sup_disjoint (h : Disjoint (f a) (f b)) : f (a ⊔ b) = f a ⊔ f b := by
  rw [map_sup_iff, h.eq_bot]
  exact bot_unique (h (f.monotone inf_le_left) (f.monotone inf_le_right))

theorem disjoint_of_map_sup (h : Disjoint a b) (hf : f (a ⊔ b) = f a ⊔ f b) :
    Disjoint (f a) (f b) := by
  rw [disjoint_iff, ← f.map_sup_iff.mp hf, h.eq_bot, map_bot]

theorem sup_of_binary (h : Disjoint (f a) (f b)) (hx : Binary a b x) :
    f (x ⊓ a) ⊔ f (x ⊓ b) = f x := by
  rw [← f.map_sup_disjoint (h.mono (f.monotone inf_le_right) (f.monotone inf_le_right)), hx]

theorem map_inf_binary (h : Disjoint (f a) (f b)) (hx : Binary a b x) :
    f (x ⊓ a) = f x ⊓ f a :=
  (Binary.sup_inf_cancel h (f.monotone inf_le_right) (f.monotone inf_le_right)).symm.trans
    (congrArg (· ⊓ f a) (f.sup_of_binary h hx))

theorem binary (h : Disjoint (f a) (f b)) (hx : Binary a b x) :
    Binary (f a) (f b) (f x) := by
  rw [Binary, ← f.map_inf_binary h hx, ← f.map_inf_binary h.symm hx.symm]
  exact f.sup_of_binary h hx

variable [MetricSpace α] [RankMetric α] [MetricSpace β] [RankMetric β]

theorem lipschitz_rdist : LipschitzWith ⟨f.scale, f.scale_nonneg⟩ f :=
  LipschitzWith.of_dist_le_mul fun _ _ => by rw [dist_eq_rdist, dist_eq_rdist]; exact f.rdist_le ..

end OAI.NumberTheory.Langlands.RankMono

end

/-!
## Strict specialization of partial meters

A rank-scaling map (such as specialization) sends a partial meter
to a meter if binary tests from generating events specialize strictly.
Such meters are stable under restriction, joint readings.
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

open scoped RankMetric

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    [Lattice β] [BoundedOrder β] [Ranked β]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {m : PMeter α S} {n : PMeter α T} {x : α}

theorem Image.disjoint {f : α → β} (hm : m.Image f) {s} (hs : MeasurableSet s) :
    Disjoint (f (m.cell s)) (f (m.cell sᶜ)) := by
  rw [← hm.cell, ← hm.cell]
  exact (m.image f).cell_disjoint_compl hs

variable (f : RankMono α β)

theorem image_of_disjoint (h : ∀ s, MeasurableSet s → Disjoint (f (m.cell s)) (f (m.cell sᶜ))) :
    m.Image f := by
  have hi {s t} (ht : MeasurableSet t) :
      f (m.cell s ⊓ m.cell t) = f (m.cell s) ⊓ f (m.cell t) :=
    f.map_inf_binary (h _ ht) ((m.splits_cell _).binary ht)
  let := Ranked.metricSpace α
  let := Ranked.metricSpace β
  apply image_of_continuous _ f.lipschitz_rdist.continuous f.map_bot
  · intro s t hs ht
    rw [m.cell_inter hs ht, hi ht]
  · intro s t hs ht
    rw [m.cell_union hs ht, f.map_sup_iff.mpr (hi ht)]

open MeasurableSpace in
theorem image_of_generateFrom {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (h : ∀ s ∈ C, Disjoint (f (m.cell s)) (f (m.cell sᶜ))) :
    m.Image f := by
  apply image_of_disjoint f
  refine Meter.event_induction hC _ h ?_ ?_ ?_ ?_
  · simp
  · intro s _ h; simpa only [compl_compl] using h.symm
  · intro s t hs ht ds dt
    have hb := (m.splits_cell t).binary hs
    rw [union_comm, cell_union _ ht hs,
      f.map_sup_iff.mpr (f.map_inf_binary ds hb),
      compl_union, cell_inter _ ht.compl hs.compl,
      f.map_inf_binary ds.symm ((m.splits_cell _).binary hs).symm,
      inf_comm, disjoint_iff, ← inf_assoc,
      (f.binary ds hb).symm.projection ds.symm]
    exact (dt.mono_left inf_le_left).eq_bot
  · intro u hu mono h
    let := Ranked.metricSpace α
    let := Ranked.metricSpace β
    have h₁ := m.tendsto_cell_iUnion hu mono
    have h₂ := m.tendsto_cell_compl hu (.iUnion hu) h₁
    have hf := f.lipschitz_rdist.continuous
    rw [disjoint_iff]
    exact tendsto_nhds_unique ((((hf.tendsto _).comp h₁).inf_nhds
      ((hf.tendsto _).comp h₂)).congr (fun i => (h i).eq_bot)) tendsto_const_nhds

theorem image_prod_iff {p : PMeter α (S × T)} :
    p.Image f ↔ p.fst.Image f ∧ p.snd.Image f := by
  refine ⟨fun h => ⟨h.fst, h.snd⟩, fun ⟨h, k⟩ => ?_⟩
  apply image_of_generateFrom f Meter.generateFrom_prod_cylinders
  rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
  · rw [← preimage_compl, ← cell_fst _ hs, ← cell_fst _ hs.compl]
    exact h.disjoint hs
  · rw [← preimage_compl, ← cell_snd _ hs, ← cell_snd _ hs.compl]
    exact k.disjoint hs

theorem Image.prod (hm : m.Image f) (hn : n.Image f) (hj : m.Joint n) :
    (m.prod n).Image f := by
  rw [image_prod_iff, hj.fst, hj.snd]
  exact ⟨hm, hn⟩

theorem Image.of_le (hm : m.Image f) {m' : PMeter α S} (h : m' ≤ m) : m'.Image f :=
  image_of_disjoint f fun _ hs => (hm.disjoint hs).mono (f.monotone (h _)) (f.monotone (h _))

theorem Image.pair (hm : m.Image f) (hn : n.Image f) (hj : m.Fits n) :
    (m.pair n).Image f := by
  rw [image_prod_iff, hj.fst]
  exact ⟨hm, hn.of_le f hj.snd⟩

theorem Splits.image (hx : m.Splits x) (hm : m.Image f) : (m.image f).Splits (f x) := by
  intro s hs
  rw [hm.cell, hm.cell]
  exact f.binary (hm.disjoint hs) (hx.binary hs)

theorem Splits.image_restrict (hx : m.Splits x) (hm : m.Image f) :
    (m.restrict x).image f = (m.image f).restrict (f x) := by
  have h := hm.of_le f hx.restrict_le
  rw [← hx.carrier_restrict, ← h.carrier, restrict_eq_of_le
    (h.mono hm f.monotone hx.restrict_le), hx.carrier_restrict]

theorem Commute.image (h : m.Commute n) (hm : m.Image f) (hn : n.Image f) :
    (m.image f).Commute (n.image f) := by
  refine ⟨by rw [hm.carrier, hn.carrier, h.carrier], fun s _ => ?_⟩
  rw [hn.cell]
  exact (h.splits_cell s).image f hm

theorem Image.measure_image (hm : m.Image f) :
    (m.image f).measure = ENNReal.ofReal f.scale • m.measure := by
  refine measure_eq_smul f.scale_nonneg fun {_} _ => ?_
  rw [hm.cell, ← f.map_bot, f.rk_apply, f.rk_apply, mul_sub]

theorem Image.law_image (hm : m.Image f) (hc : 0 < f.scale) :
    (m.image f).law = m.law := by
  refine law_eq_of_smul hc fun {_} _ => ?_
  rw [hm.cell, ← f.map_bot, f.rk_apply, f.rk_apply, mul_sub]

end OAI.NumberTheory.Langlands.PMeter

end
