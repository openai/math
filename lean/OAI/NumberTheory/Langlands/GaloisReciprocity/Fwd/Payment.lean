module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Incidence
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Informed

/-!
# Payment saturation on optics

Information of anchors is additive on slots and marker decompositions
(i.e., optical), with exact payment on any optic incidence.
On any optic the total information is given by limiting rank incidence
with the high cell.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

private theorem saturate {ι : Type*} {l : Filter ι} [l.NeBot] {f g : ι → ℝ} {x y z : ℝ}
    (hf : ∃ r, Tendsto f l (𝓝 r) ∧ r ≤ x) (hg : ∃ r, Tendsto g l (𝓝 r) ∧ r ≤ y)
    (ht : Tendsto (fun i => f i + g i) l (𝓝 z)) (h : x+y ≤ z) :
    Tendsto f l (𝓝 x) ∧ z = x+y := by
  obtain ⟨a,ha,hx⟩ := hf
  obtain ⟨b,hb,hy⟩ := hg
  have := tendsto_nhds_unique (ha.add hb) ht
  obtain rfl : a = x := by linarith
  exact ⟨ha, by linarith⟩

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotTape

def sampleInc (t : SlotTape R L X) (q : Probe L) (P : PrimePlaces R)
    (U : Set Nat.Primes) (I : t.base.Cut) (B) (E) (i) :=
  q.total U B i fun p =>
    (t.incident P p (q.depth B i p) (q.high i) B I).measure.real E

namespace Informed

variable {I : t.base.Cut}

local notation "j₀" => t.sampleInc q P U I B

private theorem add_inc {E F} (hf : MeasurableSet F) (hd : Disjoint E F) (i) :
    j₀ (E ∪ F) i = j₀ E i + j₀ F i := by
  unfold sampleInc Probe.total
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => measureReal_union hd hf

variable [LengthComplete R.G] (h : t.Informed q P U σ) (hi : t.Optic I)
    (hb : B.mass < t.width) {s u : Set X}
include h hi hb

theorem sampleInc_rect (hs : MeasurableSet s) (hu : MeasurableSet u) :
    j₀ (s ×ˢ u) =ᶠ[q.flt] fun i =>
      q.overlap P U t.base B i (t.anchor q s i) (I ⊓ (t.mark B).cell u) := by
  filter_upwards [h.reads hb] with i hread
  rw [sampleInc, Probe.overlap, Probe.total, Probe.total]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have := h.places.spec (hread p hp).mem
  rw [PMeter.measureReal_apply _ (hs.prod hu), h.incident_rect hi (hread p hp) hs hu,
    Arith.rk_sb_bot, sub_zero]
  rfl

private theorem price (hs : MeasurableSet s) (hu : MeasurableSet u) :
    ∃ r, Tendsto (j₀ (s ×ˢ u)) q.flt (𝓝 r) ∧ r ≤ t.info q s (I ⊓ (t.mark B).cell u) := by
  obtain ⟨r,ht,hr⟩ := h.laws.payment (h.test s) hb
    (v := I ⊓ _) (inf_le_right.trans (h.cell_le hb u))
  exact ⟨r, ht.congr' (h.sampleInc_rect hi hb hs hu).symm, hr⟩

omit hi hb in
private theorem high_density (s) :
    Tendsto (fun i => rk (I ⊓ t.anchor q s i) / (q.high i).mass)
      q.flt (𝓝 (q.density fun i => I ⊓ t.anchor q s i)) := by
  apply h.laws.density
  filter_upwards [h.test s] with i hi
  exact inf_le_right.trans hi

private theorem high_limit (hs : MeasurableSet s) :
    Tendsto (j₀ (s ×ˢ univ)) q.flt
      (𝓝 (B.mass * q.density fun i => I ⊓ t.anchor q s i)) := by
  refine ((h.probe.sample_mass h.horizon B).mul (h.high_density s)).congr' ?_
  filter_upwards [h.reads hb] with i hread
  rw [sampleInc, Probe.total, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have k := hread p hp
  have := h.places.spec k.mem
  rw [PMeter.measureReal_apply _ (hs.prod .univ), h.incident_prod_univ hi k hs,
    Arith.rk_sb_bot, sub_zero, PrimePlaces.sp, Arith.Specialization.rk_sp,
    h.places.weight k.mem, Arith.width, sub_zero, max_eq_left k.pos.le, one_mul,
    Probe.sampleWeight, Probe.beta, div_mul_div_comm, anchor]

private theorem saturated_univ :
    Tendsto (j₀ (univ ×ˢ univ)) q.flt (𝓝 (rk (I ⊓ (t.mark B).cell univ))) := by
  have e : q.density (fun i => I ⊓ t.anchor q univ i) = rk I / t.width := by
    refine tendsto_nhds_unique (h.high_density univ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h.fit] with i hi'
    rw [anchor, PMeter.cell_univ, h.carrier hi', hi.split.density h.toValid hi'.le]
    exact (mul_div_cancel_left₀ _ (q.high i).mass_pos.ne').symm
  rw [PMeter.cell_univ, h.carrier hb, hi.split.density h.toValid hb.le, ← e]
  exact h.high_limit hi hb .univ

private theorem saturated_right (hs : MeasurableSet s) :
    Tendsto (j₀ (s ×ˢ univ)) q.flt (𝓝 (t.info q s (I ⊓ (t.mark B).cell univ))) := by
  refine (saturate (h.price hi hb hs .univ) (h.price hi hb hs.compl .univ)
    ((h.saturated_univ hi hb).congr ?_) (h.info_compl hs _)).1
  intro i
  rw [← add_inc (hs.compl.prod .univ) ?_, ← union_prod, union_compl_self]
  exact Set.disjoint_left.mpr fun _ hw hw' => hw'.1 hw.1

private theorem saturated (hs : MeasurableSet s) (hu : MeasurableSet u) :
    Tendsto (j₀ (s ×ˢ u)) q.flt (𝓝 (t.info q s (I ⊓ (t.mark B).cell u))) ∧
    t.info q s (I ⊓ (t.mark B).cell univ) =
      t.info q s (I ⊓ (t.mark B).cell u) + t.info q s (I ⊓ (t.mark B).cell uᶜ) := by
  refine saturate (h.price hi hb hs hu) (h.price hi hb hs hu.compl)
    ((h.saturated_right hi hb hs).congr ?_) ?_
  · intro i
    rw [← add_inc (hs.prod hu.compl) ?_, ← prod_union, union_compl_self]
    exact Set.disjoint_left.mpr fun _ hw hw' => hw'.2 hw.2
  · refine ((h.gain s).supermod _ _).trans ?_
    rw [(((t.mark B).cell_disjoint_compl hu).mono inf_le_right inf_le_right).eq_bot,
      (h.gain s).bot, add_zero, PMeter.cell_univ]
    exact (h.gain s).mono (sup_le (inf_le_inf_left _ (PMeter.cell_le ..))
      (inf_le_inf_left _ (PMeter.cell_le ..)))

theorem sampleInc_limit (hs : MeasurableSet s) (hu : MeasurableSet u) :
    Tendsto (j₀ (s ×ˢ u)) q.flt (𝓝 (t.info q s (I ⊓ (t.mark B).cell u))) :=
  (h.saturated hi hb hs hu).1

theorem overlap_limit (hs : MeasurableSet s) (hu : MeasurableSet u) :
    Tendsto (fun i => q.overlap P U t.base B i (t.anchor q s i) (I ⊓ (t.mark B).cell u))
      q.flt (𝓝 (t.info q s (I ⊓ (t.mark B).cell u))) :=
  (h.sampleInc_limit hi hb hs hu).congr' (h.sampleInc_rect hi hb hs hu)

omit hi hb in
theorem optical (hs : MeasurableSet s) : t.Optical (t.info q s) where
  toGain := h.gain s
  pair hp := h.laws.split (h.efficient hs) hp
  cell hb' hu := by
    rw [Delta.Split, PMeter.cell_sup_compl _ hu]
    simpa only [top_inf_eq, PMeter.cell_univ] using
      (h.saturated h.optic_top hb' hs hu).2

private theorem info_slot_density (hs : MeasurableSet s) :
    t.info q s (I ⊓ t.slot B) = B.mass * q.density fun i => I ⊓ t.anchor q s i := by
  rw [← h.carrier hb, ← PMeter.cell_univ]
  exact tendsto_nhds_unique (h.saturated_right hi hb hs) (h.high_limit hi hb hs)

omit hb in
theorem info_optic (hs : MeasurableSet s) :
    t.info q s I = t.width * q.density fun i => I ⊓ t.anchor q s i := by
  obtain ⟨B,hb⟩ := exists_small h.bw h.width_pos
  obtain ⟨C,hc⟩ := exists_partner hb
  have o := h.optical hs
  conv_lhs => rw [← hi.split hc]
  rw [o.split_mono (h.partners_disjoint hc) (o.pair hc) inf_le_right inf_le_right,
    h.info_slot_density hi hb hs, h.info_slot_density hi hc.right_lt hs,
    ← add_mul, hc.2]

omit hb in
theorem tendsto_optic (hs : MeasurableSet s) :
    Tendsto (fun i => rk (I ⊓ t.anchor q s i) / (q.high i).mass) q.flt
      (𝓝 (t.info q s I / t.width)) := by
  rw [h.info_optic hi hs, mul_div_cancel_left₀ _ h.width_pos.ne']
  exact h.high_density s

theorem info_optic_slot (hs : MeasurableSet s) :
    t.info q s (I ⊓ t.slot B) = B.mass * (t.info q s I / t.width) := by
  rw [h.info_slot_density hi hb hs, h.info_optic hi hs,
    mul_div_cancel_left₀ _ h.width_pos.ne']

end Informed
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
