module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Optics
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# Informed slot tapes

Common hypotheses for optics of a marked slot tape. Probe payment
laws on the scalar tape, affordability condition on marker anchors.
Here we show this follows from (e.g.) cheapness on all marker events.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotTape

def anchor (t : SlotTape R L X) (q : Probe L) (s : Set X) (i : Probe.Index) :=
  (t.mark (q.high i)).cell s

/-- Anchor information against low cuts. -/
def info (t : SlotTape R L X) (q : Probe L) (s : Set X) :=
  (q.schedule t.base).delta (t.anchor q s)

/-- Valid slot tape with probe payment and fees for markers.
See `info` for information of an anchor, derived lemmas in other files. -/
structure Informed [LengthComplete R.G] (t : SlotTape R L X) (q : Probe L)
    (P : PrimePlaces R) (U : Set Nat.Primes) (σ : Measure X) : Prop
    extends valid : t.Valid P U σ where
  probe : q.Valid
  horizon : Horizon U
  places : P.ValidOn U
  laws : t.ProbeLaws q P U
  afford {s : Set X} : MeasurableSet s →
    q.Affordable t.base (t.anchor q s) (t.base.rank * σ.real s)

variable {s u : Set X}

theorem Cheap.afford (c : t.Cheap σ q) (hs : MeasurableSet s) :
    q.Affordable t.base (t.anchor q s) (t.base.rank * σ.real s) := by
  intro ε he
  filter_upwards [c.efficient hs ε he]
  rintro i ⟨y, _, hd, hy⟩
  refine ⟨y, ?_, hy⟩
  rw [dist_comm]
  exact hd

theorem Valid.probeCheap (v : t.Valid P U σ) (hq : q.Valid)
    (h : q.Affordable t.base (t.anchor q univ) (t.base.rank * σ.real univ)) :
    t.ProbeCheap q := by
  have := v.prob
  rw [v.rank, probReal_univ, mul_one, mul_comm] at h
  intro ε he
  filter_upwards [h ε he, hq.fit v.width_pos] with i hi hb
  rw [anchor, PMeter.cell_univ, v.carrier hb] at hi
  exact hi

variable [LengthComplete R.G]

theorem Valid.informed (v : t.Valid P U σ) (hq : q.Valid)
    (hU : Horizon U) (hp : P.ValidOn U) (th : q.Theory P U)
    (ha : ∀ {s}, MeasurableSet s →
      q.Affordable t.base (t.anchor q s) (t.base.rank * σ.real s)) :
    t.Informed q P U σ where
  valid := v
  probe := hq
  horizon := hU
  places := hp
  laws := th.laws v.toValid (v.probeCheap hq (ha .univ))
  afford := ha

namespace Informed

variable (h : t.Informed q P U σ)
include h

theorem fit : ∀ᶠ i in q.flt, (q.high i).mass < t.width :=
  h.probe.fit h.width_pos

theorem reads (hb : B.mass < t.width) :
    ∀ᶠ i in q.flt, ∀ p ∈ q.samples U B i, t.Reads U p (-1) (q.high i) B (q.depth B i p) := by
  filter_upwards [h.probe.lens U B, h.fit] with i hi hf p hp
  exact ⟨hi p hp, Probe.sample_mem hp, hf, hb⟩

theorem test (s) : t.Test q (t.anchor q s) := by
  filter_upwards [h.fit] with i hi
  exact h.cell_le hi _

theorem density (hs : MeasurableSet s) : q.density (t.anchor q s) = t.mult * σ.real s := by
  refine tendsto_nhds_unique (h.laws.density (h.test s)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.fit] with i hi
  rw [anchor, h.rk_cell hi hs, eq_div_iff (q.high i).mass_pos.ne']
  ring

theorem efficient (hs : MeasurableSet s) :
    t.toSlotScalar.Efficient q (t.anchor q s) where
  test := h.test s
  affordable := by
    rw [h.density hs, ← mul_assoc, mul_comm t.width, ← h.rank]
    exact h.afford hs

theorem cap (hs : MeasurableSet s) :
    (q.schedule t.base).cap (t.anchor q s) = t.base.rank * σ.real s := by
  rw [h.laws.cap (h.efficient hs), h.density hs, h.rank]; ring

theorem info_slot (hs : MeasurableSet s) (hb : B.mass < t.width) :
    t.info q s (t.slot B) = t.mult * B.mass * σ.real s := by
  rw [info, h.laws.slot (h.efficient hs) hb, h.density hs]; ring

theorem info_top (hs : MeasurableSet s) :
    t.info q s ⊤ = t.base.rank * σ.real s := (h.laws.reg.delta_top _).trans (h.cap hs)

theorem info_nonneg (s V) : 0 ≤ t.info q s V := h.laws.reg.delta_nonneg _ _

theorem info_le (s V) : t.info q s V ≤ rk V := h.laws.reg.delta_le_rk _ _

theorem info_gap (s V W) : t.info q s V ≤ t.info q s W + gap V W :=
  h.laws.reg.delta_gap _ _ _

theorem gain (s) : Delta.Gain (t.info q s) := h.laws.reg.delta_gain _

theorem info_univ (V) : t.info q univ V = rk V := by
  refine le_antisymm (h.info_le ..) ?_
  have := h.prob
  have := h.info_gap univ ⊤ V
  rw [h.info_top .univ, probReal_univ, mul_one, gap, top_inf_eq, h.rk_top, ← h.rank] at this
  linarith

theorem info_union (hs : MeasurableSet s) (hu : MeasurableSet u) (hd : Disjoint s u) (V) :
    t.info q s V + t.info q u V ≤ t.info q (s ∪ u) V := by
  have := h.prob
  have he : t.anchor q (s ∪ u) = t.anchor q s ⊔ t.anchor q u :=
    funext fun _ => PMeter.cell_union _ hs hu
  have hb := h.laws.reg.delta_add (t.anchor q s) (t.anchor q u) V V
  rw [sup_idem, ← he, h.cap hs, h.cap hu, h.cap (hs.union hu), measureReal_union hd hu,
    mul_add, sub_self, add_zero] at hb
  exact hb

theorem info_compl (hs : MeasurableSet s) (V) :
    t.info q s V + t.info q sᶜ V ≤ rk V :=
  (h.info_union hs hs.compl disjoint_compl_right V).trans (h.info_le ..)

theorem sum_info {ι : Type*} {a : Finset ι} {s : ι → Set X}
    (hs : ∀ i ∈ a, MeasurableSet (s i)) (hd : (a : Set ι).PairwiseDisjoint s) (V) :
    ∑ i ∈ a, t.info q (s i) V ≤ t.info q (⋃ i ∈ a, s i) V := by
  classical
  induction a using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact h.info_nonneg ..
  | @insert i a hi ih =>
    have hs' := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    refine (add_le_add le_rfl (ih hs' (hd.subset ?_))).trans (h.info_union
      (hs i (Finset.mem_insert_self ..)) (Finset.measurableSet_biUnion _ hs') ?_ _)
    · exact Finset.coe_subset.mpr (Finset.subset_insert ..)
    · exact disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
        hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
          (by rintro rfl; contradiction)

end Informed
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
