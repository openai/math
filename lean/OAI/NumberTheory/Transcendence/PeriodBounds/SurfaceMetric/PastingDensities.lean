module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureDensities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoordinateCharts
public import OAI.NumberTheory.Transcendence.Exponential.Flow.QuotMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.NumberTheory.Transcendence.Arcs.Chart
import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryArea
import OAI.NumberTheory.Transcendence.Arcs.Surface.Riemann


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

section General

open OAI.NumberTheory.Transcendence.Exponential.Flow

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

-- Convenience wrappers.
theorem measurableSet_image (e : OpenPartialHomeomorph X Y) {s : Set X}
    (hs : MeasurableSet s) (hs' : s ⊆ e.source) : MeasurableSet (e '' s) :=
  Arcs.Surface.meas_image_oph e hs hs'

variable [SecondCountableTopology X]

theorem countLift_split {p : X → Y} (h : IsLocalHomeomorph p) : CountLift.Split p := by
  refine ⟨fun _ => Arcs.Scene.measurableSet_image_of_local h, ?_⟩
  cases isEmpty_or_nonempty X
  · exact ⟨fun _ => ∅, fun _ => ⟨.empty, injOn_empty _⟩, Subsingleton.elim ..⟩
  choose U hu hm hi using h.isLocallyInjective
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U hu
    (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  exact ⟨_, fun n => ⟨(hu (f n)).measurableSet, hi (f n)⟩,
    (subset_univ _).antisymm hf⟩

theorem measure_le_local {μ ν : Measure X}
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ s : Set X, MeasurableSet s → s ⊆ U → μ s ≤ ν s) :
    μ ≤ ν := by
  intro s
  nth_rw 1 [← image_id s]
  refine Arcs.Surface.GeometryProof.image_le_of_local .univ ?_ (subset_univ s)
  intro x _
  obtain ⟨U,hU,h⟩ := h x
  exact ⟨U,hU, fun t ht hm => by rw [image_id]; exact h t hm (ht.trans inter_subset_right)⟩

end General

theorem restrict_iSup {X : Type*} [MeasurableSpace X]
    {ι : Sort*} (μ : ι → Measure X) {s : Set X} (hs : MeasurableSet s) :
    (⨆ i, μ i).restrict s = ⨆ i, (μ i).restrict s := by
  let ν := ⨆ i, (μ i).restrict s
  have h : (⨆ i, μ i) ≤ ν + (⊤ : Measure X).restrict sᶜ :=
    iSup_le fun i => calc
      μ i = (μ i).restrict s + (μ i).restrict sᶜ := (Measure.restrict_add_restrict_compl hs).symm
      _ ≤ _ := add_le_add (le_iSup (fun j => (μ j).restrict s) i)
        (Measure.restrict_mono_measure le_top _)
  refine le_antisymm ((Measure.restrict_mono_measure h s).trans ?_)
    (iSup_le fun i => Measure.restrict_mono_measure (le_iSup μ i) _)
  simpa only [Measure.restrict_add, Measure.restrict_restrict hs, inter_compl_self,
    Measure.restrict_empty, add_zero] using (show ν.restrict s ≤ ν from Measure.restrict_le_self)

theorem exists_measure_glue {X : Type*} [MeasurableSpace X]
    {ι : Sort*} (s : ι → Set X) (μ : ι → Measure X) (hs : ∀ i, MeasurableSet (s i))
    (h : ∀ i j, ∀ a : Set X, MeasurableSet a → a ⊆ s i → a ⊆ s j → μ i a = μ j a) :
    ∃ ν : Measure X, ∀ i, ∀ a : Set X, a ⊆ s i → ν a = μ i a := by
  refine ⟨⨆ j, (μ j).restrict (s j), fun i a ha => ?_⟩
  have g : (⨆ j, (μ j).restrict (s j)).restrict (s i) = (μ i).restrict (s i) := by
    rw [restrict_iSup _ (hs i)]
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
    · rw [Measure.restrict_restrict (hs i)]
      refine le_trans ?_ (Measure.restrict_mono (inter_subset_left (t := s j)) (le_refl (μ i)))
      rw [Measure.le_iff]
      intro a ma
      rw [Measure.restrict_apply ma, Measure.restrict_apply ma]
      exact (h j i _ (ma.inter ((hs i).inter (hs j)))
        (inter_subset_right.trans inter_subset_right)
        (inter_subset_right.trans inter_subset_left)).le
    · rw [Measure.restrict_restrict (hs i), inter_self]
  simpa only [Measure.restrict_apply' (hs i), inter_eq_left.mpr ha] using
    congrArg (fun v : Measure X => v a) g

/-- Change of variables via complex derivative. -/
theorem lintegral_image_complex (g : ℂ → ℝ≥0∞) {f : ℂ → ℂ} {s : Set ℂ}
    (hs : MeasurableSet s) (hf : ∀ z ∈ s, DifferentiableAt ℂ f z) (hj : InjOn f s) :
    ∫⁻ w in f '' s, g w =
      ∫⁻ z in s, ENNReal.ofReal (‖deriv f z‖ ^ 2) * g (f z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun z hz => ((hf z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hj g]
  exact setLIntegral_congr_fun hs fun z hz => by
    rw [Arcs.Surface.det_of_hasDeriv (hf z hz).hasDerivAt, abs_of_nonneg (sq_nonneg _)]

variable {T U S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [TopologicalSpace S]

/-- Local coordinate patch around a point of the base, lifted to a tile. -/
structure Port (p : T → S) where
  c : Tile T
  e : OpenPartialHomeomorph ℂ S
  sub : e.source ⊆ c.source
  coe : ⇑e = p ∘ c

namespace Port

variable {p : T → S}

theorem val (i : Port p) (z) : i.e z = p (i.c z) := congrFun i.coe z

theorem at_tile (hp : IsLocalHomeomorph p) (c : Tile T) {z : ℂ} (hz : z ∈ c.source) :
    ∃ i : Port p, i.c = c ∧ z ∈ i.e.source := by
  obtain ⟨f,hx,he⟩ := hp (c z)
  exact ⟨⟨c, c.trans f, inter_subset_left, by rw [he]; rfl⟩, rfl, hz, hx⟩

theorem exists_mem [IsSurface T] (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (x : S) : ∃ i : Port p, x ∈ i.e.target := by
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨c,hz,rfl⟩ := Tile.exists_center y
  obtain ⟨i,rfl,h⟩ := at_tile hp c hz
  exact ⟨i, i.val 0 ▸ i.e.map_source h⟩

variable [MeasurableSpace S] [BorelSpace S]

def paint (i : Port p) (D : Dye T) : Measure S :=
  ((volume.withDensity (D i.c)).restrict i.e.source).map i.e

theorem paint_image (i : Port p) (D : Dye T) {s : Set ℂ} (hs : MeasurableSet s)
    (hs' : s ⊆ i.e.source) :
    i.paint D (i.e '' s) = ∫⁻ z in s, D i.c z := by
  rw [paint, Measure.map_apply_of_aemeasurable
    (i.e.continuousOn.aemeasurable i.e.open_source.measurableSet)
    (measurableSet_image i.e hs hs'), Measure.restrict_apply' i.e.open_source.measurableSet,
    i.e.injOn.preimage_image_inter hs', withDensity_apply _ hs]

end Port

namespace Dye

variable {D : Dye T} {p : T → S}

theorem Change.image [TopologicalSpace U] [ChartedSpace ℂ U] {E : Dye U} {f : T → U}
    (h : D.Change f E) (hf : Hol f)
    (c : Tile T) (d : Tile U) {s : Set ℂ} (hs : MeasurableSet s)
    (hc : s ⊆ c.source) (hd : MapsTo (f ∘ c) s d.target)
    (hj : InjOn (d.symm ∘ f ∘ c) s) :
    ∫⁻ w in (d.symm ∘ f ∘ c) '' s, E d w = ∫⁻ z in s, D c z := by
  rw [lintegral_image_complex _ hs
    (fun z hz => (c.analytic d (hc hz) (hf _) (hd hz)).differentiableAt) hj]
  exact (lintegral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (subset_inter hc hd) (h c d))).symm

/-- Enough deck transformations carrying the dye to itself. -/
def Deep (D : Dye T) (p : T → S) : Prop :=
  ∀ x y, p x = p y → ∃ γ : deck p,
    γ.val x = y ∧ Hol γ.val ∧ D.Change γ.val D

variable [MeasurableSpace S] [BorelSpace S]

theorem Deep.port [SecondCountableTopology S]
    (h : D.Deep p) (i j : Port p) (a : Set S) (ha : MeasurableSet a)
    (hi : a ⊆ i.e.target) (hj : a ⊆ j.e.target) :
    i.paint D a = j.paint D a := by
  let s := i.e.symm '' a
  have hs := measurableSet_image i.e.symm ha hi
  have hs' : s ⊆ i.e.source :=
    image_subset_iff.mpr fun _ hx => i.e.map_target (hi hx)
  have im : i.e '' s = a := (i.e.symm.leftInvOn.mono hi).image_image
  rw [← im, i.paint_image D hs hs', ← withDensity_apply _ hs]
  symm
  refine Arcs.Surface.GeometryProof.image_eq_of_local i.e hs hs' ?_ .rfl
  intro z hz
  let w := j.e.symm (i.e z)
  have zj : i.e z ∈ j.e.target := hj <| im ▸ mem_image_of_mem _ hz
  have wj : w ∈ j.e.source := j.e.map_target zj
  obtain ⟨γ,he,hγ,hD⟩ := h (i.c z) (j.c w) (by
    rw [← i.val, ← j.val]; exact (j.e.right_inv zj).symm)

  -- On a neighborhood of z, this deck transformation identifies
  -- the two patches over the base. Use its dye-compatibility.
  let k := i.c.trans (γ.val.toOpenPartialHomeomorph.trans j.c.symm)
  have zk : z ∈ k.source :=
    ⟨i.sub (hs' hz), trivial,
      show γ.val (i.c z) ∈ j.c.target by rw [he]; exact j.c.map_source (j.sub wj)⟩
  have kw : k z = w := (congrArg j.c.symm he).trans (j.c.left_inv (j.sub wj))
  refine ⟨_, inter_mem (k.open_source.mem_nhds zk)
    ((k.continuousAt zk) (j.e.open_source.mem_nhds (kw.symm ▸ wj))), ?_⟩
  intro t ht mt
  have kt : t ⊆ k.source := fun _ hx => (ht hx).2.1
  have jt : MapsTo (γ.val ∘ i.c) t j.c.target := fun _ hx => (kt hx).2.2
  have it : t ⊆ i.c.source := fun _ hx => (kt hx).1
  have g : j.e '' (k '' t) = i.e '' t := by
    rw [← image_comp]
    refine EqOn.image_eq (fun x hx => ?_)
    change j.e (j.c.symm (γ.val (i.c x))) = _
    rw [j.val, i.val]
    exact (congrArg p (j.c.right_inv (jt hx))).trans (deck_act γ _)
  rw [← g, j.paint_image D (measurableSet_image k mt kt)
    (image_subset_iff.mpr fun _ hx => (ht hx).2.2), withDensity_apply _ mt]
  exact hD.image hγ i.c j.c mt it jt (k.injOn.mono kt)

open OAI.NumberTheory.Transcendence.Exponential.Flow

variable {μ : Measure S}

omit [BorelSpace S] in
theorem LocalMeasureDensity.port (h : D.LocalMeasureDensity p μ) (i : Port p) {s : Set ℂ} (hs : MeasurableSet s)
    (hs' : s ⊆ i.e.source) :
    μ (i.e '' s) = ∫⁻ z in s, D i.c z := by
  rw [i.coe]
  exact h i.c hs (hs'.trans i.sub) (i.coe ▸ i.e.injOn.mono hs')

variable [IsSurface T]

omit [IsSurface T] in
theorem lift_tile [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T] [T1Space T]
    (hp : IsLocalHomeomorph p) (μ : Measure S) (c : Tile T)
    {s : Set ℂ} (hs : MeasurableSet s)
    (hs' : s ⊆ c.source) (hj : InjOn (p ∘ c) s) :
    CountLift.lift p μ (c '' s) = μ ((p ∘ c) '' s) := by
  rw [image_comp]
  refine CountLift.patch (countLift_split hp) μ
    (measurableSet_image c.toOpenPartialHomeomorph hs hs') ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
  exact congrArg c (hj hx hy hxy)

theorem tints_of_local (hp : IsLocalHomeomorph p)
    (h : ∀ (c : Tile T), ∀ z ∈ c.source, ∃ U ∈ 𝓝 z, ∀ t : Set ℂ,
      MeasurableSet t → t ⊆ c.source ∩ U → InjOn (p ∘ c) t →
      μ ((p ∘ c) '' t) = ∫⁻ w in t, D c w) :
    D.LocalMeasureDensity p μ := by
  borelize T
  intro c s hs hs' hj
  rw [← lift_tile hp μ c hs hs' hj, ← withDensity_apply _ hs]
  refine Arcs.Surface.GeometryProof.image_eq_of_local c.toOpenPartialHomeomorph hs hs' ?_ .rfl
  intro z hz
  obtain ⟨U,hU,h⟩ := h c z (hs' hz)
  refine ⟨U,hU, fun t ht mt => ?_⟩
  have ts := ht.trans inter_subset_left
  rw [lift_tile hp μ c mt (ts.trans hs') (hj.mono ts), withDensity_apply _ mt]
  exact h t mt (subset_inter (ts.trans hs') (ht.trans inter_subset_right)) (hj.mono ts)

theorem tints_of_port (hp : IsLocalHomeomorph p)
    (h : ∀ i : Port p, ∀ s : Set ℂ, MeasurableSet s → s ⊆ i.e.source →
      μ (i.e '' s) = ∫⁻ z in s, D i.c z) :
    D.LocalMeasureDensity p μ := by
  refine tints_of_local hp fun c z hz => ?_
  obtain ⟨i,rfl,hi⟩ := Port.at_tile hp c hz
  refine ⟨_, i.e.open_source.mem_nhds hi, fun t mt ht _ => ?_⟩
  rw [← i.coe]
  exact h i t mt (ht.trans inter_subset_right)

variable [SecondCountableTopology S]

theorem tints_measure (hp : IsLocalHomeomorph p) (hd : D.Deep p) :
    D.LocalMeasureDensity p (D.measure p) := by
  obtain ⟨ν,h⟩ := exists_measure_glue (fun i : Port p => i.e.target) (fun i => i.paint D)
    (fun i => i.e.open_target.measurableSet) hd.port
  refine Classical.epsilon_spec (p := D.LocalMeasureDensity p) ⟨ν, tints_of_port hp ?_⟩
  intro i s hs hs'
  rw [h i _ (image_subset_iff.mpr fun _ hz => i.e.map_source (hs' hz))]
  exact i.paint_image D hs hs'

theorem change_id_measure [MeasurableSpace T] [BorelSpace T] (hd : D.Change id D) :
    D.LocalMeasureDensity id (D.measure id) :=
  tints_measure (fun _ => ⟨.refl T,trivial,rfl⟩) (fun _ _ h => ⟨1,h,contMDiff_id,hd⟩)

end Dye

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
