module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Profiles
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows.Bands
public import Mathlib.MeasureTheory.Function.SimpleFunc
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Piecewise-constant actions on a shell

Finite measurable partitions indexed by ι via `σ : SimpleFunc Xi ι`.

`C.paint σ T`: act by Ainf arrays, using the partition into regions.
`paint_on` characterizes on each region.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN MT Analysis.Langlands.Square MeasureTheory Filter
open Arrows.Scene.Windows
open scoped Ac

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
variable {p : ℕ} [Fact p.Prime] {m : Mode} {s : ℝ}
variable (C : WChip G p m s)
variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
variable {h : ℝ} {f : Image} {A D : Set Xi}

local notation "W" => G.socket.W
local notation "E" => G.socket.W.eval
local notation "X" => G.socket.cell

/-! ## Regions -/

@[expose] public section

/-- Part of the dual on a measurable set (implicitly intersected with shell). -/
def region (A : Set Xi) (h : ℝ) : Sb (E h (X T)) :=
  C.val T h (A.indicator (flat p s h))

theorem val_indicator (hf : Valid p s h f) (hA : MeasurableSet A) :
    C.val T h (A.indicator f) = C.val T h f ⊓ C.region T A h := by
  rw [region, ← C.val_inf T hf ((valid_flat ..).indicator hA)]
  refine C.val_congr T (hf.indicator hA) (hf.inf ((valid_flat ..).indicator hA)) ?_
  filter_upwards [hf.nonneg, hf.le_flat] with x hx he
  by_cases e : x ∈ A <;> simp [e, hx, he]

theorem val_union (hf : Valid p s h f) (hA : MeasurableSet A) (hD : MeasurableSet D) :
    C.val T h ((A ∪ D).indicator f) = C.val T h (A.indicator f) ⊔ C.val T h (D.indicator f) := by
  rw [← C.val_sup T (hf.indicator hA) (hf.indicator hD)]
  refine C.val_congr T (hf.indicator (hA.union hD)) ((hf.indicator hA).sup (hf.indicator hD)) ?_
  filter_upwards [hf.nonneg] with x hx
  by_cases a : x ∈ A <;> by_cases d : x ∈ D <;>
    simp [Set.indicator, a, d, hx]

theorem region_union (hA : MeasurableSet A) (hD : MeasurableSet D) (h : ℝ) :
    C.region T (A ∪ D) h = C.region T A h ⊔ C.region T D h :=
  C.val_union T (valid_flat ..) hA hD

theorem region_mono (hA : MeasurableSet A) (hD : MeasurableSet D) (hsub : A ⊆ D) (h : ℝ) :
    C.region T A h ≤ C.region T D h := by
  rw [← Set.union_eq_self_of_subset_left hsub, C.region_union T hA hD]
  exact le_sup_left

theorem region_inter (hA : MeasurableSet A) (hD : MeasurableSet D) (h : ℝ) :
    C.region T (A ∩ D) h = C.region T A h ⊓ C.region T D h := by
  rw [region, ← Set.indicator_indicator, C.val_indicator T ((valid_flat ..).indicator hD) hA]
  exact inf_comm ..

theorem region_univ (h : ℝ) : C.region T Set.univ h = ⊤ := by
  rw [region, Set.indicator_univ, C.val_flat]

theorem region_empty (h : ℝ) : C.region T ∅ h = ⊥ := by
  rw [region, Set.indicator_empty]
  exact C.val_zero T h

theorem compl_region (hA : MeasurableSet A) (h : ℝ) :
    IsCompl (C.region T A h) (C.region T Aᶜ h) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff,
    ← C.region_inter T hA hA.compl, ← C.region_union T hA hA.compl]
  simp [region_empty, region_univ]

theorem coherent_region (hA : MeasurableSet A) :
    (W).Coherent (C.region T A) := by
  intro a b t st
  rw [← drop_le _ st, region, region, C.drop_val T st ((valid_flat ..).indicator hA)]
  have hp := ((valid_flat p s a).indicator hA).peel st
  refine C.val_mono T hp ((valid_flat ..).indicator hA) ?_
  filter_upwards [hp.le_flat] with x hx
  by_cases e : x ∈ A
  · rwa [Set.indicator_of_mem e]
  · simp [e, peel, st.nonneg]

end

/-! ## Finite stripes -/

variable {ι : Type*} [Finite ι]

-- Ext criterion for all val, not just top.
public theorem cover_val (σ : SimpleFunc Xi ι) (hf : Valid p s h f)
    (u : Sb (E h (X T)))
    (hu : ∀ i, C.val T h ((σ ⁻¹' {i}).indicator f) ≤ u) :
    C.val T h f ≤ u := by
  have all (J : Set ι) : C.val T h ((σ ⁻¹' J).indicator f) ≤ u := by
    induction J, Set.toFinite J using Set.Finite.induction_on with
    | empty =>
      rw [Set.preimage_empty, Set.indicator_empty]
      exact (C.val_zero T h).trans_le bot_le
    | @insert i J _ _ ih =>
      rw [← Set.singleton_union, Set.preimage_union,
        C.val_union T hf (σ.measurableSet_fiber _) (σ.measurableSet_preimage _)]
      exact sup_le (hu i) ih
  simpa using all Set.univ

@[expose] public def stripes (σ : SimpleFunc Xi ι) :
    (W).Bands (G.socket.wireFor T).row ι where
  piece i := C.region T (σ ⁻¹' {i})
  other i := C.region T (σ ⁻¹' {i})ᶜ
  coherent_piece i := C.coherent_region T (σ.measurableSet_fiber i)
  coherent_other i := C.coherent_region T (σ.measurableSet_fiber i).compl
  isCompl i := C.compl_region T (σ.measurableSet_fiber i)
  piece_le {i j} ne := C.region_mono T (σ.measurableSet_fiber i)
    (σ.measurableSet_fiber j).compl (fun _ h k => ne (Eq.trans h.symm k))
  cover h u hu := (C.val_flat T h).symm.trans_le (C.cover_val T σ (valid_flat ..) u hu)

variable (σ : SimpleFunc Xi ι)

public theorem stripe_ext {Y : (W).HC} {g g' : Mor (X T) Y}
    (eq : ∀ i h, ∀ x ∈ C.region T (σ ⁻¹' {i}) h, (E h).map g x = (E h).map g' x) :
    g = g' :=
  (C.stripes T σ).ext_arrow eq

theorem stripes_stable : (C.stripes T σ).Stable (C.act T) :=
  fun i _ => C.stable T ((valid_flat ..).indicator (σ.measurableSet_fiber i))

/-- Action of piecewise Ainf scalars. -/
public def paint (σ : SimpleFunc Xi ι) (T : Type) [Finite T] [AddCommGroup T] [PPow p T] :
    (ι → AinfC p) →+* Mor (X T) (X T) :=
  (C.stripes T σ).extend (C.act T) (C.stripes_stable T σ)

public section

theorem paint_on (z : ι → AinfC p) (i : ι) {x}
    (hx : x ∈ C.region T (σ ⁻¹' {i}) h) :
    (E h).map (C.paint σ T z) x = (E h).map (C.act T (z i)) x :=
  (C.stripes T σ).extend_apply _ _ _ i hx

theorem paint_const (z : AinfC p) :
    C.paint σ T (fun _ => z) = C.act T z :=
  (C.stripes T σ).extend_const ..

theorem paint_push (z : ι → AinfC p) (i : ι) (u : Sb (E h (X T)))
    (hu : u ≤ C.region T (σ ⁻¹' {i}) h) :
    ((E h).map (C.paint σ T z)).push u = ((E h).map (C.act T (z i))).push u := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx, (C.paint_on T σ z i (hu hx)).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx, C.paint_on T σ z i (hu hx)⟩

theorem stable_paint (hf : Valid p s h f) (z : ι → AinfC p) :
    ((E h).map (C.paint σ T z)).push (C.val T h f) ≤ C.val T h f := by
  rw [Mor.push_le_iff]
  refine C.cover_val T σ hf _ fun i => ?_
  rw [C.val_indicator T hf (σ.measurableSet_fiber i), ← Mor.push_le_iff,
    C.paint_push T σ z i _ inf_le_right, Mor.push_le_iff]
  exact inf_le_left.trans (Mor.push_le_iff.mp (C.stable T hf (z i)))

variable {T} {U : Type} [Finite U] [AddCommGroup U] [PPow p U]

theorem paint_natural (a : T →+ U) (z : ι → AinfC p) :
    C.paint σ U z ≫ₐ G.socket.castMap a = G.socket.castMap a ≫ₐ C.paint σ T z := by
  refine C.stripe_ext U σ fun i h x hx => ?_
  have ha : (E h).map (G.socket.castMap a) x ∈ C.region T (σ ⁻¹' {i}) h :=
    C.push_val_le a ((valid_flat ..).indicator (σ.measurableSet_fiber i)) ⟨x, hx, rfl⟩
  rw [AF.map_seq, AF.map_seq, Mor.seq_apply, Mor.seq_apply,
    C.paint_on U σ z i hx, C.paint_on T σ z i ha,
    ← Mor.seq_apply, ← Mor.seq_apply, ← AF.map_seq, ← AF.map_seq, C.act_natural]

end

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
