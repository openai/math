module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSystem
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Coordinate charts on marked spreads

Formal étale coordinates give holomorphic charts over every complex
embedding of the coefficient field. At the fixed embedding we pull the
charts back to the marked universal cover.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open AlgebraicGeometry Filter
open scoped _root_.Topology

variable {W : MarkedSpread} {ι : Type} [Fintype ι]

@[expose] public section

/-- Holomorphic section of the coordinate map, over one fixed embedding. -/
structure CoordinateChart (t : ι → W.A) (s : Set (ι → ℂ)) (p : (ι → ℂ) → W.A →+* ℂ) : Prop where
  isOpen : IsOpen s
  hol (r : W.A) : AnalyticOnNhd ℂ (fun x => p x r) s
  coord {x} : x ∈ s → ∀ j, p x (t j) = x j
  const (x y) : (p x).comp (algebraMap W.E W.A) = (p y).comp (algebraMap W.E W.A)

/-- Points at an embedding of the ground field. -/
abbrev ComplexFiber (W : MarkedSpread) (τ : W.E →+* ℂ) :=
  (Sp.map (algebraMap W.E W.A)).An (Sp.pt τ)

/-- Every point of each complex fiber has a compatible open coordinate chart. -/
def HasCoordinateCharts (t : ι → W.A) : Prop :=
  ∀ (τ : W.E →+* ℂ) (x : W.ComplexFiber τ),
    ∃ e : OpenPartialHomeomorph (W.ComplexFiber τ) (ι → ℂ), x ∈ e.source ∧
      (∀ y k, e y k = y.val.toRingHom (t k)) ∧
      CoordinateChart t e.target (fun z => (e.symm z).val.toRingHom)

end

private lemma complexFiber_comp {τ : W.E →+* ℂ} (x : W.ComplexFiber τ) :
    x.val.toRingHom.comp (algebraMap W.E W.A) = τ := by
  have h := x.property
  rw [Sp.map_pt] at h
  simpa using congrArg Scheme.pt.toRingHom h

open Analytic in
public theorem hasCoordinateCharts {t : ι → W.A} (h : (algebraMap W.E W.A).FormalChart t) :
    HasCoordinateCharts t := by
  intro τ x
  have ch := Sp.chart_map (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    h x.val.support
  obtain ⟨c, hx, e⟩ := ch.exists_anChart (x := x)
    (fun j => Sp.raw (t j)) (fun _ => Sp.regAt_raw _ _)
  simp only [Sp.eval_raw] at e
  refine ⟨c.toOpenPartialHomeomorph, hx, fun y => congrFun (congrFun e y),
    c.open_target, fun r z hz => ?_, fun hz j => ?_,
    fun _ _ => (complexFiber_comp _).trans (complexFiber_comp _).symm⟩
  · exact ((Sp.regAt_toRingHom_apply (k := .hol) _ r).comp
      (regAt_subtype_val.comp (c.regOn_symm hz))).analyticAt
  · exact (congrFun (congrFun e _) j).symm.trans (congrFun (c.right_inv hz) j)

private lemma exists_localHomeomorph_to_complexFiber (W : MarkedSpread) :
    ∃ f : W.Cover → W.ComplexFiber (algebraMap W.E ℂ), IsLocalHomeomorph f ∧
      ∀ y, (f y).val.toRingHom = (W.pointAt y).toRingHom := by
  let f : W.Cover → W.ComplexFiber (algebraMap W.E ℂ) := fun y =>
    ⟨Sp.pt (W.pointAt y).toRingHom, by
      rw [Sp.map_pt, Sp.toRingHom_pt]
      exact congrArg _ (RingHom.ext (W.pointAt y).commutes)⟩
  have cf : Continuous f := (Sp.continuous_pt W.continuous_pointAt).subtype_mk _
  have pointAt (y) : (f y).val.toRingHom = (W.pointAt y).toRingHom := Sp.toRingHom_pt _
  refine ⟨f, ?_, pointAt⟩
  let v (x : W.ComplexFiber (algebraMap W.E ℂ)) : W.Pt :=
    { x.val.toRingHom with commutes' := DFunLike.congr_fun (complexFiber_comp x) }
  let g := fun x => (⟨W.coord (v x), v x, rfl⟩ : W.locus)
  have cg : Continuous g := continuous_induced_rng.mpr
    (continuous_pi fun _ => Sp.continuous_toRingHom continuous_subtype_val _)
  have eq : g ∘ f = W.π := funext fun x => Subtype.ext (by
    rw [← coord_pointAt]
    exact funext fun _ => DFunLike.congr_fun (pointAt x) _)
  have h : IsLocalHomeomorph (g ∘ f) := eq.symm ▸ W.isCoveringMap.isLocalHomeomorph
  suffices hg : IsHomeomorph g from h.of_comp hg.isOpenEmbedding.isLocalHomeomorph cf
  refine isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨.of_comp cf cg (h.isOpenMap.isQuotientMap h.continuous (eq.symm ▸ W.surjective)),
      fun x y e => Subtype.ext ?_⟩
  have h' : v x = v y := W.coord_injective (congrArg Subtype.val e)
  rw [← Sp.pt_toRingHom x.val, ← Sp.pt_toRingHom y.val]
  exact congrArg _ (congrArg AlgHom.toRingHom h')

public theorem CoordinateChart.mono {t : ι → W.A} {s : Set (ι → ℂ)} {p : (ι → ℂ) → W.A →+* ℂ}
    (h : CoordinateChart t s p) {u : Set (ι → ℂ)} (hu : IsOpen u) (sub : u ⊆ s) :
    CoordinateChart t u p :=
  ⟨hu, fun r => (h.hol r).mono sub, fun hx => h.coord (sub hx), h.const⟩

/-- Pull the coordinate charts back along a local homeomorphism to a complex fiber. -/
public theorem HasCoordinateCharts.pullback {T : Type} [TopologicalSpace T] {τ : W.E →+* ℂ}
    {t : ι → W.A} (h : HasCoordinateCharts t) {f : T → W.ComplexFiber τ} (hf : IsLocalHomeomorph f)
    {p : T → W.A →+* ℂ} (hp : ∀ y, (f y).val.toRingHom = p y) (x : T) :
    ∃ e : OpenPartialHomeomorph T (ι → ℂ), x ∈ e.source ∧
      (∀ y k, e y k = p y (t k)) ∧
      CoordinateChart t e.target (fun z => p (e.symm z)) := by
  obtain ⟨d, dx, rfl⟩ := hf x
  obtain ⟨c, cx, read, hc⟩ := h _ (d x)
  let e := d.trans c
  have coords (y k) : e y k = p y (t k) :=
    (read _ _).trans (DFunLike.congr_fun (hp y) _)
  refine ⟨e, ⟨dx, cx⟩, coords, e.open_target, fun r z hz => ?_, fun hz j => ?_, fun u v => ?_⟩
  · refine (hc.hol r z hz.1).congr ?_
    filter_upwards [e.open_target.eventually_mem hz] with w hw
    rw [← hp, show d (e.symm w) = c.symm w from d.right_inv hw.2]
  · exact (coords _ j).symm.trans (congrFun (e.right_inv hz) j)
  · rw [← hp, ← hp, complexFiber_comp, complexFiber_comp]

/-- The pulled-back charts on the universal cover at the distinguished embedding. -/
public theorem HasCoordinateCharts.coverChart {t : ι → W.A} (h : HasCoordinateCharts t)
    (x : W.Cover) :
    ∃ e : OpenPartialHomeomorph W.Cover (ι → ℂ), x ∈ e.source ∧
      (∀ y k, e y k = W.pointAt y (t k)) ∧
      CoordinateChart t e.target (fun z => (W.pointAt (e.symm z)).toRingHom) := by
  obtain ⟨f, hf, hp⟩ := exists_localHomeomorph_to_complexFiber W
  exact h.pullback hf hp x

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
