module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Tile
import Mathlib.Analysis.Convex.Measure

/-!
# From local corner prices to monicity

Given almost-localized Hall prices and support translations,
show monicity on a simplex layer and every measurable piece.
We will apply this lemma in a huge category. Packets here can
overlap; no Vitali needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology

variable {ι : Type} [Fintype ι] {C : Ac} [Abel C] [EMeasured C] {X Z : C}
  {v : ι → ℝ} {Q : Aperture ι} {s t : Set (ι → ℝ)}

structure Slide (Q : Aperture ι) (v : ι → ℝ)
    (x : Screen ι X) (z : Screen ι Z) (f : Mor X Z) : Prop where
  hit_open {s t : Set (ι → ℝ)} :
    IsCompact s → IsOpen t → (∀ y ∈ s, y + v ∈ t) → f.push (x.mask s) ≤ z.mask t
  pay {p : ι → ℝ} {w : ℝ} {t : Set (ι → ℝ)} :
    0 < w → Q.packet p w ⊆ interior x.region →
    IsOpen t → (∀ y ∈ Q.packet p w, y + v ∈ t) →
    ENNReal.ofReal (x.u * volume.real (Q.packet p w)) ≤
      (elen C).eGap (f.push x.hi) (z.mask tᶜ)


namespace Slide

private lemma core (x : Screen ι X) (hs : MeasurableSet s) {ε : NNReal} (hp : 0 < ε) :
    ∃ k ⊆ s ∩ interior x.region, IsCompact k ∧
      (elen C).eGap (x.mask s) (x.mask k) ≤ (ε : ℝ≥0∞) ∧
      (elen C).eGap (x.mask kᶜ) (x.mask sᶜ) ≤ (ε : ℝ≥0∞) := by
  have hsub : s ∩ interior x.region ⊆ x.region := inter_subset_right.trans interior_subset
  have hf : volume (s ∩ interior x.region) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt Tile.small).ne
  have hε : 0 < (ε : ℝ≥0∞) / ENNReal.ofReal x.u :=
    ENNReal.div_pos ((ENNReal.coe_pos.mpr hp).ne') ENNReal.ofReal_ne_top
  obtain ⟨k, hk, cp, vol⟩ :=
    (hs.inter isOpen_interior.measurableSet).exists_isCompact_sdiff_lt hf hε.ne'
  refine ⟨k, hk, cp, ?_⟩
  rw [x.eGap hs cp.measurableSet, x.eGap cp.measurableSet.compl hs.compl,
    show kᶜ \ sᶜ = s \ k by ext; simp [and_comm], and_self, ENNReal.ofReal_mul x.u_pos.le]
  have : volume ((s \ k) ∩ x.region) ≤ volume ((s ∩ interior x.region) \ k) :=
    measure_mono_ae ((Tile.ae_interior ι x.B).mono fun _ h y => ⟨⟨y.1.1, h y.2⟩, y.1.2⟩)
  exact (mul_le_mul' le_rfl (ENNReal.ofReal_toReal_le.trans (this.trans vol.le))).trans_eq
    (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr x.u_pos).ne' ENNReal.ofReal_ne_top)

private lemma of_core (x : Screen ι X) (a : Sb X) (hs : MeasurableSet s)
    (h : ∀ k ⊆ s ∩ interior x.region, IsCompact k → x.mask k ≤ a) : x.mask s ≤ a := by
  rw [← (elen_faithful _).eGap_eq_zero, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun _ hp _ => ?_
  obtain ⟨_, hk, cp, le, _⟩ := core x hs hp
  rw [zero_add]
  exact ((elen _).eGap_anti_right _ (h _ hk cp)).trans le

private lemma of_core_compl (x : Screen ι X) (a : Sb X) (hs : MeasurableSet s)
    (h : ∀ k ⊆ sᶜ ∩ interior x.region, IsCompact k → a ≤ x.mask kᶜ) : a ≤ x.mask s := by
  rw [← (elen_faithful _).eGap_eq_zero, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun _ hp _ => ?_
  obtain ⟨_, hk, cp, _, le⟩ := core x hs.compl hp
  rw [compl_compl] at le
  rw [zero_add]
  exact ((elen _).eGap_mono_left (h _ hk cp) _).trans le

variable {x : Screen ι X} {z : Screen ι Z} {f : Mor X Z} (m : Slide Q v x z f)
include m

lemma hit (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ y ∈ s, y ∈ x.region → y + v ∈ t) : f.push (x.mask s) ≤ z.mask t := by
  rw [Mor.push_le_iff]
  refine of_core x _ hs fun k hk cp => Mor.push_le_iff.mp ?_
  refine of_core_compl z _ ht fun l hl cl =>
    m.hit_open cp cl.isClosed.isOpen_compl fun y hy hn =>
      (hl hn).1 (h y (hk hy).1 (interior_subset (hk hy).2))

lemma paid {p w} (hw : 0 < w) (sub : Q.packet p w ⊆ interior x.region) (ht : MeasurableSet t)
    (h : ∀ y ∈ Q.packet p w, y + v ∉ t) :
    ENNReal.ofReal (x.u * volume.real (Q.packet p w)) ≤
      (elen C).eGap (f.push x.hi) (z.mask t) := by
  refine ENNReal.le_of_forall_pos_le_add fun _ hp _ => ?_
  obtain ⟨k, hk, cp, le, _⟩ := core z ht hp
  refine (m.pay hw sub cp.isClosed.isOpen_compl
    (fun y hy hn => h y hy (hk hn).1)).trans ?_
  rw [compl_compl]
  exact ((elen _).eGap_triangle _ (z.mask t) _).trans (add_le_add le_rfl le)

lemma kernel_packet {p w} (hw : 0 < w) (sub : Q.packet p w ⊆ interior x.region) :
    x.hi ⊓ f.pull z.lo ≤ x.mask (Q.packet p w)ᶜ := by
  let q := Q.packet p w
  have hq : MeasurableSet q := (Q.compact_packet ..).measurableSet
  let t := {z | z - v ∉ q}
  have ht : MeasurableSet t := hq.compl.preimage (by fun_prop)
  let K := f.pull (z.mask t) ⊓ x.hi
  have km : x.mask qᶜ ≤ K :=
    le_inf (Mor.push_le_iff.mp (m.hit hq.compl ht fun y hy _ => by simpa [t]))
      (x.le_hi hq.compl)
  refine (le_inf (inf_le_right.trans (f.pull_mono (z.lo_le ht))) inf_le_left).trans
    (show K ≤ x.mask qᶜ from ?_)
  have e := (elen C).eGap_chain inf_le_right km
  rw [x.eGap_compl hq, Screen.size, inter_eq_left.mpr (sub.trans interior_subset),
    (elen C).eGap_inf_right _ le_rfl, ← (elen C).eGap_gc] at e
  rw [← (elen_faithful _).eGap_eq_zero, ← nonpos_iff_eq_zero,
    ← ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (x.u * volume.real q))
      ENNReal.ofReal_ne_top]
  have le := m.paid hw sub ht fun y hy => by simpa [t]
  rw [add_comm, zero_add]
  exact (add_le_add le le_rfl).trans_eq e



omit m in
private lemma packet_nhds (Q : Aperture ι) (a : ι → ℝ) (hs : s ∈ 𝓝 a) :
    ∃ p w, 0 < w ∧ Q.packet p w ∈ 𝓝 a ∧ Q.packet p w ⊆ s := by
  obtain ⟨b, hb⟩ : (interior Q.q).Nonempty := by
    by_contra hn
    have sub : Q.q ⊆ frontier Q.q := fun c hc => ⟨subset_closure hc, fun h => hn ⟨c, h⟩⟩
    exact Q.vol_pos.ne' (by rw [measureReal_def,
      measure_mono_null sub (Q.convex.addHaar_frontier volume), ENNReal.toReal_zero])
  have h : Tendsto (fun w : ℝ => a - w • b) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 0))).smul_const b)
  obtain ⟨w, sub, hw⟩ := ((Q.packet_small h (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    hs).and self_mem_nhdsWithin).exists
  change 0 < w at hw
  refine ⟨_, w, hw, ?_, sub⟩
  have hq : w • Q.q ∈ 𝓝 (w • b) := by
    rw [← mem_interior_iff_mem_nhds, interior_smul₀ hw.ne']
    exact ⟨_, hb, rfl⟩
  have lim : Tendsto (fun y => y - (a - w • b)) (𝓝 a) (𝓝 (w • b)) := by
    simpa using (tendsto_id (x := 𝓝 a)).sub_const (a - w • b)
  filter_upwards [lim.eventually hq] with y hy
  exact ⟨_, rfl, _, hy, add_sub_cancel ..⟩

lemma kernel : x.hi ⊓ f.pull z.lo ≤ x.lo := by
  refine of_core_compl x _ MeasurableSet.empty fun k hk cp => ?_
  have : ∃ t, k ⊆ t ∧ MeasurableSet t ∧ x.hi ⊓ f.pull z.lo ≤ x.mask tᶜ := by
    refine cp.induction_on ⟨∅, subset_rfl, MeasurableSet.empty, by rw [compl_empty]; exact inf_le_left⟩
      (fun _ _ st ⟨_, h, ht⟩ => ⟨_, st.trans h, ht⟩) ?_ ?_
    · rintro _ _ ⟨_, su, hu, u⟩ ⟨_, tv, hv, v⟩
      refine ⟨_, union_subset_union su tv, hu.union hv, ?_⟩
      rw [compl_union, x.inter hu.compl hv.compl]
      exact le_inf u v
    · intro a ha
      obtain ⟨_, _, hw, nh, sub⟩ := packet_nhds Q a (isOpen_interior.mem_nhds (hk ha).2)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds nh, _, subset_rfl, (Q.compact_packet ..).measurableSet,
        m.kernel_packet hw sub⟩
  obtain ⟨_, kt, ht, h⟩ := this
  exact h.trans (x.mono ht.compl cp.measurableSet.compl (compl_subset_compl.mpr kt))


lemma find {u} (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u)
    (h : ∀ y ∈ s, y ∈ x.region → y + v ∈ t → y ∈ u) :
    x.mask s ⊓ f.pull (z.mask t) ≤ x.mask u := by
  let q := {y | y + v ∈ t}
  have hq : MeasurableSet q := ht.preimage (by fun_prop)
  let g := s ∩ (x.region ∩ q)
  have hg : MeasurableSet g := hs.inter (Tile.meas.inter hq)
  have tr : x.mask g ≤ f.pull (z.mask t) := Mor.push_le_iff.mp
    (m.hit hg ht fun _ hy _ => hy.2.2)
  rw [show x.mask s = x.mask g ⊔ x.mask (s \ g) by
    rw [← x.union hg (hs.diff hg), union_sdiff_cancel (show g ⊆ s from inter_subset_left)]]
  rw [sup_inf_assoc_of_le _ tr]
  refine sup_le (x.mono hg hu (fun y hy => h y hy.1 hy.2.1 hy.2.2)) (?_ : _ ≤ x.mask u)
  refine le_trans ?_ (m.kernel.trans (x.lo_le hu))
  refine le_inf (inf_le_left.trans (x.le_hi (hs.diff hg))) ?_
  rw [show z.lo = z.mask tᶜ ⊓ z.mask t by rw [← z.inter ht.compl ht, compl_inter_self]; rfl,
    Mor.pull_inf]
  exact inf_le_inf (Mor.push_le_iff.mp (m.hit (hs.diff hg) ht.compl
    (fun _ hy hz hy' => hy.2 ⟨hy.1, hz, hy'⟩))) le_rfl

end Slide
end OAI.NumberTheory.Langlands.LatticeModifications.Hum
