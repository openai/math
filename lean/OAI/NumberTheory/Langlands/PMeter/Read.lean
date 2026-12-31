module

public import OAI.NumberTheory.Langlands.PartialTrim
public import OAI.NumberTheory.Langlands.Meter.Read

/-!
# Laws and compatible readings
-/

@[expose] public section

noncomputable section

/-!
## Laws of partial meters
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

open scoped ENNReal

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable (m : PMeter α S)

instance : IsZeroOrProbabilityMeasure m.law := by
  change IsZeroOrProbabilityMeasure (m.tight rfl).law
  infer_instance

theorem measure_univ_pos (h : m.carrier ≠ ⊥) : 0 < m.measure univ := by
  rw [measure_univ, ENNReal.ofReal_pos, sub_pos]
  exact rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm h))

theorem prob (h : m.carrier ≠ ⊥) : IsProbabilityMeasure m.law :=
  ⟨ENNReal.inv_mul_cancel (m.measure_univ_pos h).ne' (measure_ne_top _ _)⟩

theorem ae_law : ae m.law = ae m.measure := (m.tight rfl).ae_law

theorem smul_law : m.measure univ • m.law = m.measure := (m.tight rfl).smul_law

theorem measureReal_eq_mul_law (s) :
    m.measure.real s = (rk m.carrier - rk (⊥ : α)) * m.law.real s := by
  simpa [RankIcc.rk_eq] using (m.tight rfl).measureReal_eq_mul_law s

theorem rk_cell {s} (hs : MeasurableSet s) :
    rk (m.cell s) - rk (⊥ : α) = (rk m.carrier - rk (⊥ : α)) * m.law.real s := by
  rw [← m.measureReal_apply hs, m.measureReal_eq_mul_law]

@[simp] theorem law_bot : (⊥ : PMeter α S).law = 0 := by simp [law]

@[simp] theorem law_map (f : S → T) (hf : Measurable f) : (m.map f hf).law = m.law.map f := by
  rw [law, law, measure_univ, measure_univ, carrier_map, measure_map,
    Measure.map_smul _ hf.aemeasurable]

theorem law_fst (p : PMeter α (S × T)) : p.fst.law = p.law.map Prod.fst := law_map ..

theorem law_snd (p : PMeter α (S × T)) : p.snd.law = p.law.map Prod.snd := law_map ..

variable {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
variable {m} {n : PMeter β S} {c : ℝ}

theorem measure_eq_smul (hc : 0 ≤ c) (h : ∀ {s}, MeasurableSet s →
    rk (m.cell s) - rk (⊥ : α) = c * (rk (n.cell s) - rk (⊥ : β))) :
    m.measure = ENNReal.ofReal c • n.measure := by
  apply Measure.ext
  intro s hs
  rw [m.measure_apply hs, Measure.smul_apply, n.measure_apply hs, h hs, ENNReal.ofReal_mul hc,
    smul_eq_mul]

theorem law_eq_of_smul (hc : 0 < c) (h : ∀ {s}, MeasurableSet s →
    rk (m.cell s) - rk (⊥ : α) = c * (rk (n.cell s) - rk (⊥ : β))) :
    m.law = n.law := by
  have hc' := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [law, law, measure_eq_smul hc.le h, Measure.smul_apply, smul_smul, smul_eq_mul,
    mul_comm _ (n.measure univ), ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr hc'), mul_assoc,
    ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, mul_one]

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Pairing partial meters of unequal carrier
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {m : PMeter α S} {n : PMeter α T} {x : α}

namespace Fits

theorem carrier_pair (h : m.Fits n) : (m.pair n).carrier = m.carrier := by
  rw [← carrier_fst, h.fst]

theorem splits_cell (h : m.Fits n) (s : Set S) : n.Splits (m.cell s) := by
  have hj : m.Joint (m.pair n).snd := ⟨_, h.fst, rfl⟩
  exact (hj.commute.symm.splits_cell s).mono h.snd

theorem splits (h : m.Fits n) : n.Splits m.carrier := h.splits_cell _

theorem le (h : m.Fits n) : m.carrier ≤ n.carrier := h.splits.le

theorem snd_eq (h : m.Fits n) : (m.pair n).snd = n.restrict m.carrier := by
  rw [← h.carrier_pair, ← carrier_snd, restrict_eq_of_le h.snd]

theorem joint (h : m.Fits n) : m.Joint (n.restrict m.carrier) :=
  ⟨_, h.fst, h.snd_eq⟩

theorem splits_pair (h : m.Fits n) :
    (m.pair n).Splits x ↔ m.Splits x ∧ n.Splits x := by
  rw [splits_prod_iff, h.fst, h.snd_eq, h.splits.splits_restrict, ← and_assoc]
  exact and_iff_left_of_imp fun hx => hx.1.le

/-- The maximality property of pairing. -/
theorem le_pair (h : m.Fits n) {p : PMeter α (S × T)} :
    p ≤ m.pair n ↔ p.fst ≤ m ∧ p.snd ≤ n := by
  rw [prod_le_iff, h.fst, h.snd_eq, h.splits.le_restrict, ← and_assoc]
  exact and_iff_left_of_imp fun hp => by rw [carrier_snd, ← carrier_fst]; exact carrier_le hp.1

theorem pair_le (h : m.Fits n) {m' : PMeter α S} {n' : PMeter α T}
    (h' : m'.Fits n') (hm : m ≤ m') (hn : n ≤ n') : m.pair n ≤ m'.pair n' :=
  h'.le_pair.mpr ⟨h.fst.le.trans hm, h.snd.trans hn⟩

theorem cell_pair (h : m.Fits n) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (m.pair n).cell (s ×ˢ t) = m.cell s ⊓ n.cell t := by
  rw [cell_rect _ hs ht, h.fst, h.snd_eq, h.splits.cell_restrict, ← inf_assoc,
    inf_eq_left.mpr (m.cell_le _)]

theorem mono_right (h : m.Fits n) {n' : PMeter α T} (hn : n ≤ n') : m.Fits n' :=
  ⟨_, h.fst, h.snd.trans hn⟩

end Fits

theorem pair_unique {p : PMeter α (S × T)} (hf : p.fst = m) (hs : p.snd ≤ n) :
    m.pair n = p := by
  have h : m.Fits n := ⟨p, hf, hs⟩
  refine (eq_of_le (h.le_pair.mpr ⟨hf.le, hs⟩) ?_).symm
  rw [h.carrier_pair, ← carrier_fst, hf]

theorem Joint.fits (h : m.Joint n) : m.Fits n := ⟨_, h.fst, h.snd.le⟩

theorem Joint.pair (h : m.Joint n) : m.pair n = m.prod n := pair_unique h.fst h.snd.le

/-- Exact criterion for restricting both sides. -/
theorem Fits.sub_iff (h : m.Fits n) {m' : PMeter α S} {n' : PMeter α T}
    (hm : m' ≤ m) (hn : n' ≤ n) : m'.Fits n' ↔ n'.Splits m'.carrier := by
  refine ⟨Fits.splits, fun hx => ?_⟩
  have hp := h.splits_pair.mpr ⟨m'.splits_carrier.mono hm, hx.mono hn⟩
  refine ⟨(m.pair n).restrict m'.carrier, ?_, ?_⟩
  · rw [hp.fst_restrict, h.fst, restrict_eq_of_le hm]
  · rw [le_iff_carrier_le ((snd_le hp.restrict_le).trans h.snd) hn, carrier_snd,
      hp.carrier_restrict]
    exact hx.le

theorem Fits.restrict_left (h : m.Fits n) (hx : m.Splits x) (hy : n.Splits x) :
    (m.restrict x).Fits n :=
  (h.sub_iff hx.restrict_le le_rfl).mpr (by rw [hx.carrier_restrict]; exact hy)

theorem Fits.restrict_pair (h : m.Fits n) (hx : m.Splits x) (hy : n.Splits x) :
    (m.pair n).restrict x = (m.restrict x).pair n := by
  have hp := h.splits_pair.mpr ⟨hx, hy⟩
  symm
  exact pair_unique (by rw [hp.fst_restrict, h.fst]) ((snd_le hp.restrict_le).trans h.snd)

end OAI.NumberTheory.Langlands.PMeter

end

/-!
## Reading partial meters

`p.Read m f` means the p-pushforward along f is a restriction of m.
For equality require also carrier equality, or use `p.map f _ = m`.
-/

section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.PMeter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

variable {Ω : Type*} [MeasurableSpace Ω] (p : PMeter α Ω)

@[simp] theorem map_id : p.map id measurable_id = p := ext fun _ hs => cell_map _ hs

theorem map_map {f : Ω → S} {g : S → T} (hf : Measurable f) (hg : Measurable g) :
    (p.map f hf).map g hg = p.map (g ∘ f) (hg.comp hf) := by
  refine ext fun s hs => ?_
  rw [cell_map _ hs, cell_map _ hs, cell_map _ (hg hs), preimage_comp]

theorem map_congr {f g : Ω → S} {hf : Measurable f} {hg : Measurable g}
    (h : f =ᵐ[p.measure] g) : p.map f hf = p.map g hg := by
  have e : ((p.tight rfl).map f hf).loose = ((p.tight rfl).map g hg).loose :=
    congrArg _ (Meter.map_congr _ h)
  simpa only [Meter.loose_map, loose_tight] using e

structure Read (m : PMeter α S) (f : Ω → S) : Prop where
  measurable : Measurable f
  map_le : p.map f measurable ≤ m

theorem read_map (f : Ω → S) (hf : Measurable f) : p.Read (p.map f hf) f := ⟨hf, le_rfl⟩

theorem read_id : p.Read p id := ⟨_, p.map_id.le⟩

theorem read_fst (q : PMeter α (S × T)) : q.Read q.fst Prod.fst := q.read_map _ _

theorem read_snd (q : PMeter α (S × T)) : q.Read q.snd Prod.snd := q.read_map _ _

variable {p} {m : PMeter α S} {n : PMeter α T}

theorem Joint.left (h : m.Joint n) : (m.prod n).Read m Prod.fst := ⟨_, h.fst.le⟩

theorem Joint.right (h : m.Joint n) : (m.prod n).Read n Prod.snd := ⟨_, h.snd.le⟩

theorem Fits.left (h : m.Fits n) : (m.pair n).Read m Prod.fst := ⟨_, h.fst.le⟩

theorem Fits.right (h : m.Fits n) : (m.pair n).Read n Prod.snd := ⟨_, h.snd⟩

namespace Read

variable {f : Ω → S} (h : p.Read m f)
include h

theorem mono {p' : PMeter α Ω} {m' : PMeter α S} (hp : p' ≤ p) (hm : m ≤ m') :
    p'.Read m' f := ⟨_, (map_mono hp _ _).trans (h.map_le.trans hm)⟩

theorem splits : m.Splits p.carrier := (p.splits_carrier.map _ _).mono h.map_le

theorem le : p.carrier ≤ m.carrier := h.splits.le

theorem map_eq (hc : p.carrier = m.carrier) : p.map f h.measurable = m :=
  eq_of_le h.map_le ((carrier_map ..).trans hc)

theorem cell_le {s} (hs : MeasurableSet s) : p.cell (f ⁻¹' s) ≤ m.cell s :=
  (cell_map _ hs).ge.trans (h.map_le s)

theorem map_measure_le : p.measure.map f ≤ m.measure := measure_le h.map_le

theorem ae {P : S → Prop} (hp : ∀ᵐ s ∂m.measure, P s) : ∀ᵐ x ∂p.measure, P (f x) :=
  ae_of_ae_map h.measurable.aemeasurable (ae_mono h.map_measure_le hp)

theorem map_eq_restrict : p.map f h.measurable = m.restrict p.carrier := by
  simpa only [carrier_map] using (restrict_eq_of_le h.map_le).symm

theorem cell_eq {s} (hs : MeasurableSet s) :
    p.cell (f ⁻¹' s) = p.carrier ⊓ m.cell s := by
  rw [← cell_map (hf := h.measurable) _ hs, h.map_eq_restrict, h.splits.cell_restrict]

theorem trans {g : S → T} (hg : m.Read n g) : p.Read n (g ∘ f) :=
  ⟨hg.measurable.comp h.measurable,
    (map_map _ _ _).ge.trans ((map_mono h.map_le _ _).trans hg.map_le)⟩

theorem map (g : S → T) (hg : Measurable g) : p.Read (m.map g hg) (g ∘ f) :=
  h.trans (m.read_map _ _)

theorem ae_eq [MeasurableEq S] {g} (k : p.Read m g) : f =ᵐ[p.measure] g := by
  let q := p.tight rfl
  have he : q.map f h.measurable = q.map g k.measurable :=
    Meter.loose_injective (by
      rw [Meter.loose_map, Meter.loose_map]
      exact h.map_eq_restrict.trans k.map_eq_restrict.symm)
  exact (q.map_eq_iff).mp he

end Read

theorem fst_map_pair {f : Ω → S} {g : Ω → T} (hf : Measurable f) (hg : Measurable g) :
    (p.map (fun x => (f x, g x)) (hf.prodMk hg)).fst = p.map f hf :=
  map_map _ _ _

theorem snd_map_pair {f : Ω → S} {g : Ω → T} (hf : Measurable f) (hg : Measurable g) :
    (p.map (fun x => (f x, g x)) (hf.prodMk hg)).snd = p.map g hg :=
  map_map _ _ _

namespace Read

variable {f : Ω → S} {g : Ω → T}

theorem fits (h : p.Read m f) (k : p.Read n g) (hc : p.carrier = m.carrier) : m.Fits n :=
  ⟨_, (fst_map_pair h.measurable k.measurable).trans (h.map_eq hc),
    (snd_map_pair h.measurable _).le.trans k.map_le⟩

theorem joint (h : p.Read m f) (k : p.Read n g) (hc : p.carrier = m.carrier)
    (hc' : p.carrier = n.carrier) : m.Joint n :=
  ⟨_, (fst_map_pair h.measurable k.measurable).trans (h.map_eq hc),
    (snd_map_pair h.measurable _).trans (k.map_eq hc')⟩

theorem pair (h : p.Read m f) (k : p.Read n g) (hj : m.Fits n) :
    p.Read (m.pair n) (fun x => (f x, g x)) :=
  ⟨h.measurable.prodMk k.measurable, hj.le_pair.mpr
    ⟨(fst_map_pair _ k.measurable).le.trans h.map_le, (snd_map_pair h.measurable _).le.trans k.map_le⟩⟩

theorem prod (h : p.Read m f) (k : p.Read n g) (hj : m.Joint n) :
    p.Read (m.prod n) (fun x => (f x, g x)) := by
  rw [← hj.pair]
  exact h.pair k hj.fits

end Read

@[simp] theorem joint_self (m : PMeter α S) : m.Joint m := m.read_id.joint m.read_id rfl rfl

@[simp] theorem fits_self (m : PMeter α S) : m.Fits m := m.joint_self.fits

theorem fits_of_le {n : PMeter α S} (h : m ≤ n) : m.Fits n := m.fits_self.mono_right h

theorem Joint.symm (h : m.Joint n) : n.Joint m :=
  h.right.joint h.left (h.carrier_prod.trans h.carrier) h.carrier_prod

theorem Joint.map_left (h : m.Joint n) (f : S → Ω) (hf : Measurable f) :
    (m.map f hf).Joint n :=
  (h.left.map f hf).joint h.right (by rw [carrier_map, h.carrier_prod])
    (h.carrier_prod.trans h.carrier)

theorem Joint.map_right (h : m.Joint n) (g : T → Ω) (hg : Measurable g) :
    m.Joint (n.map g hg) :=
  (h.symm.map_left _ _).symm

theorem Fits.map_left (h : m.Fits n) (f : S → Ω) (hf : Measurable f) :
    (m.map f hf).Fits n :=
  (h.left.map f hf).fits h.right (by rw [carrier_map, h.carrier_pair])

theorem Fits.map_right (h : m.Fits n) (g : T → Ω) (hg : Measurable g) :
    m.Fits (n.map g hg) :=
  h.left.fits (h.right.map g hg) h.carrier_pair

theorem Fits.pair_map {Ω' : Type*} [MeasurableSpace Ω'] (h : m.Fits n)
    (f : S → Ω) (hf : Measurable f) (g : T → Ω') (hg : Measurable g) :
    (m.map f hf).pair (n.map g hg) = (m.pair n).map (Prod.map f g) (hf.prodMap hg) := by
  have hj := (h.map_left f hf).map_right g hg
  exact (((h.left.map f hf).pair (h.right.map g hg) hj).map_eq
    (by rw [hj.carrier_pair, carrier_map, h.carrier_pair])).symm

end OAI.NumberTheory.Langlands.PMeter

end
