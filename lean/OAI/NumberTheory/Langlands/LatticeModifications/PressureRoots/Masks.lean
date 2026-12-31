module

import Mathlib.Topology.Algebra.Module.Cardinality

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale

/-!
# Foot refinement onto matrix-entry boxes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Langlands Topology.Langlands

open FieldSetup Langlands.Plaque Langlands.MGL Filter Set
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

attribute [local instance] actionReanchor

open _root_.Topology _root_.NumberField _root_.MeasureTheory

private lemma ballMask {H Y : Type} [TopologicalSpace H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] [MetricSpace Y] {g : H → Y} (hg : IsEmbedding g)
    (μ : Measure H) [SFinite μ] {a : H} {U : Set H} (hU : U ∈ 𝓝 a) :
    ∃ r > 0, ∃ s : Jordan μ, (s : Set H) = g ⁻¹' Metric.closedBall (g a) r ∧
      IsClosed (s : Set H) ∧ (s : Set H) ∈ 𝓝 a ∧ (s : Set H) ⊆ U := by
  obtain ⟨K,hK,ha,sub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  rw [mem_interior_iff_mem_nhds,hg.toIsInducing.nhds_eq_comap] at ha
  obtain ⟨V,hV,h⟩ := mem_comap.mp ha
  obtain ⟨t,ht,st⟩ := Metric.mem_nhds_iff.mp hV
  let f (x) := dist (g x) (g a)
  have cf := hg.continuous.dist (continuous_const (y := g a))
  -- As in ../../Jordan/Subdivision, discard the countably many levels of positive measure.
  have cnt : {r | 0 < μ (f ⁻¹' {r})}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion
      (fun _ => (isClosed_singleton.preimage cf).measurableSet)
      fun _ _ e => (disjoint_singleton.mpr e).preimage _
  obtain ⟨r,⟨hr,lt⟩,nr⟩ := (cnt.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr ht)
  have hc : IsClosed (f ⁻¹' Iic r) := isClosed_Iic.preimage cf
  have sk : f ⁻¹' Iic r ⊆ K := fun x hx => h (st (lt_of_le_of_lt (show f x ≤ r from hx) lt))
  have j : IsJordan μ (f ⁻¹' Iic r) :=
    ⟨⟨hc.measurableSet, measure_mono_null (cf.frontier_preimage_subset _) (by
        rw [frontier_Iic]
        exact le_bot_iff.mp (not_lt.mp nr))⟩,
      hc.closure_eq.symm ▸ hK.of_isClosed_subset hc sk⟩
  exact ⟨r,hr,⟨_,j⟩,rfl,hc,
    hg.continuous.continuousAt (Metric.closedBall_mem_nhds _ hr),
    sk.trans (sub.trans interior_subset)⟩

/-- Infinite component entries. -/
def entries {n : ℕ} (x : Offset n F) (v : InfinitePlace F) : Fin n → Fin n → v.Comp :=
  (x.val v).val

open scoped Matrix.Norms.Operator in
private lemma emb_entries : IsEmbedding (entries (n := S.n) (F := F)) := by
  have hv (v : InfinitePlace F) :
      IsEmbedding (fun x : MGL S.n v.Comp => (x.val : Fin S.n → Fin S.n → v.Comp)) :=
    Units.isOpenEmbedding_val.isEmbedding
  exact (IsEmbedding.piMap hv).comp IsEmbedding.subtypeVal

def MatrixMask {n : ℕ} (s : Set (Offset n F)) : Prop :=
  ∃ r > 0, s = entries ⁻¹' Metric.closedBall (entries 1) r


variable [HaveLocale]

private lemma refineFoot (f : l.geometry.Foot) {K : Subgroup l.J} (hK : IsCO K) :
    ∃ t : Finset l.geometry.Foot,
      (∀ g ∈ t, MatrixMask (g.mask : Set (Offset S.n F)) ∧
        IsClosed (g.mask : Set (Offset S.n F)) ∧ g.Reads K) ∧
      f.trace ⊆ ⋃ g ∈ t, g.trace := by
  classical
  let := l.geometry_OK.isHaarMeasure
  let d := l.geometry.shift f.base
  have each (x : Offset S.n F) :
      ∃ g : l.geometry.Foot,
        (MatrixMask (g.mask : Set (Offset S.n F)) ∧
          IsClosed (g.mask : Set (Offset S.n F)) ∧ g.Reads K) ∧
        d ⁻¹' g.trace ∈ 𝓝 x := by
    obtain ⟨U,hU,h⟩ := l.geometry_OK.uniform_reads hK.isCompact
      (isCompact_singleton (x := d x))
    obtain ⟨r,hr,s,eq,hc,ha,sub⟩ := ballMask (emb_entries (S := S)) l.geometry.ν hU
    refine ⟨⟨d x,s⟩, ⟨⟨r,hr,eq⟩,hc,?_⟩, ?_⟩
    · refine (h _ rfl).mono (prod_mono ?_ Subset.rfl)
      exact subset_trans hc.closure_subset sub
    · have tx : Tendsto (x⁻¹ * ·) (𝓝 x) (𝓝 1) := by
        simpa using tendsto_const_nhds (x := x⁻¹) |>.mul (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)
      have e : ∀ᶠ y in 𝓝 x, x⁻¹*y ∈ s := tx ha
      filter_upwards [e] with y hy
      refine ⟨x⁻¹*y,hy,?_⟩
      change l.geometry.shift (d x) _ = d y
      simp [d,l.geometry_OK.shift_shift]

  choose g hg covers using each
  obtain ⟨t,-,ht⟩ := f.mask.property.compact.elim_nhds_subcover _ (fun x _ => covers x)
  refine ⟨t.image g, ?_, ?_⟩
  · intro f hf
    obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hf
    exact hg x
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht (subset_closure hx))
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem g hy,hxy⟩

lemma MSAnchor.matrix_cover {b : Bank} {v0 : Venue l y} {A : Badges}
    (a : MSAnchor b v0 A) (r : Station I l y) :
    ∃ t : Finset (MSAnchor b v0 A), (∀ g ∈ t, ∀ z, MatrixMask ((g.foot z).mask :
      Set (Offset S.n F))) ∧ (∀ g ∈ t, a.Tight → g.Tight) ∧ a.domain r ⊆ regions r t := by
  choose K hK _ using a.chart
  choose t ht cover using fun z => refineFoot (a.foot z) (hK z)
  let c (i : ∀ z, ↥(t z)) : MSAnchor b v0 A :=
    { a with
      foot z := i z
      closed z := (ht z _ (i z).2).2.1
      chart z := ⟨_,hK z,(ht z _ (i z).2).2.2⟩ }
  have hc := finite_range c
  refine ⟨hc.toFinset, ?_, ?_, ?_⟩
  · intro g hg z
    obtain ⟨i,rfl⟩ := hc.mem_toFinset.mp hg
    exact (ht z _ (i z).2).1
  · intro g hg
    obtain ⟨i,rfl⟩ := hc.mem_toFinset.mp hg
    exact id
  · intro x hx
    choose f hf hy using fun z => mem_iUnion₂.mp (cover z (hx.2.1 z))
    exact mem_iUnion₂.mpr ⟨c (fun z => ⟨_,hf z⟩), hc.mem_toFinset.mpr ⟨_,rfl⟩, hx.1,hy,hx.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
