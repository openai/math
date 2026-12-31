module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Chart
public import OAI.NumberTheory.Langlands.Meter.Joint
import OAI.NumberTheory.Langlands.Meter.Separate

/-! Interpreting enclosure identities. Tests imply equality of scalar readings and in turn
pointwise equality whenever jointly represented. Scalar probes suffice to check commutation.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

theorem kernel_continuous : Continuous fun p : d.M × d.M => d.K p.1 p.2 :=
  (d.v.continuous.comp continuous_fst).inner (d.v.continuous.comp continuous_snd)

theorem kernel_row_continuous (m) : Continuous (fun x => d.K x m) :=
  d.v.continuous.inner continuous_const

theorem kernel_flip (x y) : conj (d.K y x) = d.K x y :=
  inner_conj_symm ..

theorem kernel_separate {x y} (h : ∀ m, d.K x m = d.K y m) : x = y := by
  apply d.v.injective
  apply sub_eq_zero.mp
  rw [← @inner_self_eq_zero ℂ]
  rw [inner_sub_right, inner_sub_left, inner_sub_left]
  change d.K x x - d.K y x - (d.K x y - d.K y y) = _
  rw [h,h y,sub_self,sub_self,sub_self]

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]

/-- The scalar coordinate of a label tested against a marker m. -/
def coord (x : Meter α d.M) (m) :=
  x.map (fun p => d.K p m) (d.kernel_row_continuous m).measurable

variable {d} {x y z : Meter α d.M} {m : d.M}

namespace Test

variable [RankCC α] (h : d.Test m x y z)
include h

theorem joint : y.Joint z := h.commute.symm.joint

private theorem cell_le_compact {U : Set ℂ} (u : IsOpen U)
    {K} (k : IsCompact K) (ku : K ⊆ (fun p : d.M × d.M => d.K p.1 p.2) ⁻¹' U) :
    (y.prod z).cell K ≤ (d.coord x m).cell U := by
  suffices ∃ F, MeasurableSet F ∧ K ⊆ F ∧ (y.prod z).cell F ≤ (d.coord x m).cell U by
    obtain ⟨F,f,a,b⟩ := this
    exact ((y.prod z).cell_mono k.measurableSet f a).trans b
  refine k.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, .empty, subset_rfl, by simp⟩
  · rintro V W e ⟨F,f,a,b⟩
    exact ⟨F,f,e.trans a,b⟩
  · rintro V W ⟨F,f,a,b⟩ ⟨G,g,c,e⟩
    exact ⟨F ∪ G, f.union g, union_subset_union a c,
      by rw [Meter.cell_union _ f g]; exact sup_le b e⟩
  · rintro ⟨p,q⟩ pq
    obtain ⟨T,t,tc,tu⟩ := exists_mem_nhds_isClosed_subset (u.mem_nhds (show d.K p q ∈ U from ku pq))
    obtain ⟨F,G,f,g,a,b,c⟩ := isOpen_prod_iff.mp
      (isOpen_interior.preimage d.kernel_continuous) p q (mem_interior_iff_mem_nhds.mpr t)
    refine ⟨F ×ˢ G, mem_nhdsWithin_of_mem_nhds ((f.prod g).mem_nhds ⟨a,b⟩), _,
      (f.prod g).measurableSet, subset_rfl, ?_⟩
    rw [h.joint.cell_prod f.measurableSet g.measurableSet, coord, Meter.cell_map _ u.measurableSet]
    exact h.enclose f.measurableSet g.measurableSet u
      ((closure_minimal (image_subset_iff.mpr (c.trans (preimage_mono interior_subset))) tc).trans tu)

private theorem cell_le {A} (a : MeasurableSet A) :
    (y.prod z).cell ((fun p : d.M × d.M => d.K p.1 p.2) ⁻¹' A) ≤ (d.coord x m).cell A := by
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (gap_nonneg ..)
  have ne := (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  have ka := d.kernel_continuous.measurable a
  obtain ⟨K,sub,k,err⟩ := ka.exists_isCompact_sdiff_lt (measure_ne_top (y.prod z).measure _) ne
  obtain ⟨U,au,u,-,err'⟩ := a.exists_isOpen_sdiff_lt (measure_ne_top (d.coord x m).measure _) ne
  rw [zero_add, ← add_halves ε]
  refine (gap_triangle _ ((y.prod z).cell K) _).trans (add_le_add ?_ ?_)
  · rw [Meter.gap_cell _ ka k.measurableSet]
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp err).le
  · refine (gap_mono_left (h.cell_le_compact u k (sub.trans (preimage_mono au))) _).trans ?_
    rw [Meter.gap_cell _ u.measurableSet a]
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp err').le

/-- Scalar coordinate read on product. -/
theorem read : (y.prod z).Read (d.coord x m) (fun p => d.K p.1 p.2) := by
  refine ⟨d.kernel_continuous.measurable, ?_⟩
  ext A a
  rw [Meter.cell_map _ a]
  have c := (d.coord x m).cell_isCompl a
  have b := (y.prod z).cell_isCompl (d.kernel_continuous.measurable a)
  exact (Meter.Binary.sup_inf_cancel c.1 (h.cell_le a) (h.cell_le a.compl)).symm.trans
    (by rw [preimage_compl, b.sup_eq_top, top_inf_eq])

variable {Ω : Type*} [MeasurableSpace Ω]

theorem value {p : Meter α Ω} {X Y Z}
    (hx : p.Read x X) (hy : p.Read y Y) (hz : p.Read z Z) :
    ∀ᵐ ω ∂p.measure, d.K (X ω) m = d.K (Y ω) (Z ω) :=
  ((hx.trans (x.read_map _ (d.kernel_row_continuous m).measurable)).eq_iff
    ((hy.prod hz).trans h.read)).mp rfl

theorem commute_transfer {p : Meter α Ω} (hy : p.Commute y) (hz : p.Commute z) :
    p.Commute (d.coord x m) := by
  rw [← h.read.map_eq]
  exact (hy.prod_right hz h.joint).map_right _ _

theorem flip {n w} (h' : d.Test n w z y) :
    d.coord x m = (d.coord w n).map conj (by fun_prop) :=
  h.read.eq
    (((h.joint.right.prod h.joint.left).trans h'.read).map ..)
    (.of_forall fun _ => (d.kernel_flip ..).symm)

omit [RankCC α] in
theorem push {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β] (f : RankHom α β) :
    d.Test m (x.push f) (y.push f) (z.push f) where
  commute := h.commute.push f
  enclose a b u k := by
    rw [Meter.cell_push, Meter.cell_push, Meter.cell_push, ← InfHomClass.map_inf]
    exact f.monotone (h.enclose a b u k)

end Test

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Commutation can be tested on scalar coordinates. -/
theorem commute_of_coord {p : Meter α Ω}
    (h : ∀ m, p.Commute (d.coord x m)) : p.Commute x := by
  intro A _
  let := Ranked.metricSpace α
  rw [← x.map_id]
  apply x.cell_of_separates p.Splits p.isClosed_splits p.splits_bot p.splits_top
    (fun a => a.sup) (fun a => a.inf) measurable_id
  intro a b ne
  obtain ⟨m,m'⟩ := not_forall.mp (mt d.kernel_separate ne)
  obtain ⟨U,V,u,v,i,j,k⟩ := t2_separation m'
  have c := d.kernel_row_continuous m
  refine ⟨_, c.measurable u.measurableSet, ?_, c.continuousAt (u.mem_nhds i), ?_⟩
  · rw [← Meter.cell_map _ u.measurableSet (hf := c.measurable)]
    exact h m U u.measurableSet
  · rw [← preimage_compl]
    exact c.continuousAt (mem_of_superset (v.mem_nhds j) k.symm.subset_compl_right)

variable {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]

theorem push_coord (f : RankHom α β) (x : Meter α d.M) (m) :
    (d.coord x m).push f = d.coord (x.push f) m :=
  Meter.push_map ..

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
