module

public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.Density.Basic
public import OAI.Yamabe.Manifolds.Gram.Gram
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.Gram.Basic
public import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! Regularity of metric density. -/

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {r : ℕ∞} {s : Set X} {x : X}

namespace Gram

lemma smoothAt_density {g : Gram E} {e : (Fin n → ℝ) →L[ℝ] E} (hg : IsGram g) (he : Injective e) :
    SmoothAt r (fun p : Gram E × ((Fin n → ℝ) →L[ℝ] E) => p.1.density p.2) (g,e) := by
  have h := contDiffAt_density (r := ⊤) _ _ hg he
  exact SmoothAt.of_eventually_contDiffAt
    ((h.eventually (by simp)).mono fun _ hy => hy.of_le le_top)

lemma smoothAt_relativeDensity [FiniteDimensional ℝ E] {g h : Gram E} (hg : IsGram g)
    (hh : IsGram h) :
    SmoothAt r (fun p : Gram E × Gram E => p.1.relativeDensity p.2) (g,h) := by
  have hs := contDiffAt_relativeDensity (r := ⊤) hg hh
  exact SmoothAt.of_eventually_contDiffAt
    ((hs.eventually (by simp)).mono fun _ hy => hy.of_le le_top)

end Gram

namespace Bundle

variable {P : VectorBundle X E} {g h : X → Gram E}

-- local conveniences (bundle API has similar)
private lemma is_gram (hg : P.SmoothFiberMetricWithin r g s x) : IsGram (g x) :=
  hg.2.self_of_nhdsWithin (mem_insert ..)

private lemma frame_smoothWithin (hg : P.SmoothFiberMetricWithin r g s x) :
    SmoothWithin r (fun y => (g y).pull (P.frame x y).toContinuousLinearMap) s x := hg.1

lemma SmoothFiberMetricWithin.rel [FiniteDimensional ℝ E]
    (hg : P.SmoothFiberMetricWithin r g s x) (hh : P.SmoothFiberMetricWithin r h s x) :
    SmoothWithin r (fun y => (g y).relativeDensity (h y)) s x := by
  have hs := Gram.smoothAt_relativeDensity (r := r)
    ((is_gram hg).pull (A := (P.frame x x).toContinuousLinearMap) (P.frame x x).injective)
    ((is_gram hh).pull (A := (P.frame x x).toContinuousLinearMap) (P.frame x x).injective)
  refine (hs.comp_smoothWithin_of_eq ((frame_smoothWithin hg).prodMk (frame_smoothWithin hh)) rfl).congr_of_insert (fun y _ => ?_)
  exact (Gram.relativeDensity_pull _ _ (p := (P.frame x y).toContinuousLinearMap) (P.frame x y).bijective).symm

lemma SmoothFiberMetricWithin.density (hg : P.SmoothFiberMetricWithin r g s x)
    {e : X → (Fin n → ℝ) →L[ℝ] E}
    (he : ((1 : VectorBundle X (Fin n → ℝ)).hom P).SmoothSectionWithin r e s x) (hi : Injective (e x)) :
    SmoothWithin r (fun y => (g y).density (e y)) s x := by
  let b (y) := (P.frame x y).symm.toContinuousLinearMap.comp (e y)
  have hb : SmoothWithin r b s x := he
  have hs := Gram.smoothAt_density (r := r)
    ((is_gram hg).pull (A := (P.frame x x).toContinuousLinearMap) (P.frame x x).injective)
    (show Injective (b x) from (P.frame x x).symm.injective.comp hi)
  refine (hs.comp_smoothWithin_of_eq ((frame_smoothWithin hg).prodMk hb) rfl).congr_of_insert (fun y _ => ?_)
  change _ = ((g y).pull (P.frame x y).toContinuousLinearMap).density (b y)
  rw [Gram.density_pull]
  refine congrArg (g y).density ?_
  exact ContinuousLinearMap.ext fun _ => ((P.frame x y).apply_symm_apply _).symm

end Bundle

variable [Model X E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Riemannian
variable {g h : Riemannian X}

lemma SmoothMetricWithin.smoothWithin_relativeDensity [FiniteDimensional ℝ E]
    (hg : g.SmoothMetricWithin r s x) (hh : h.SmoothMetricWithin r s x) :
    SmoothWithin r (g.relativeDensity h) s x :=
  Bundle.SmoothFiberMetricWithin.rel hg hh

lemma SmoothMetricOn.smoothOn_relativeDensity [FiniteDimensional ℝ E]
    (hg : g.SmoothMetricOn r s) (hh : h.SmoothMetricOn r s) :
    SmoothOn r (g.relativeDensity h) s :=
  fun x hx => SmoothMetricWithin.smoothWithin_relativeDensity (hg x hx) (hh x hx)

lemma density_equivAt (g : Riemannian X) (x) : (g.density n).EquivariantAt x := Gram.density_comp _
lemma density_equivOn (g : Riemannian X) : (g.density n).EquivariantOn s := fun x _ => density_equivAt g x

lemma SmoothMetricOn.density_goodPosOn (hg : g.SmoothMetricOn r s) (n : ℕ) :
    (g.density n).RegularPositiveOn s := by
  refine ⟨⟨density_equivOn g, fun x hx e => ?_⟩,
    fun x hx _ he => (Bundle.is_gram (hg x hx)).density_pos he.injective⟩
  have hc := Gram.continuous_density.continuousAt.comp_continuousWithinAt
    ((Bundle.frame_smoothWithin (hg x hx)).continuousWithinAt.prodMk (continuousWithinAt_const (b := e)))
  exact hc.congr (fun y _ => (Gram.density_pull ..).symm) (Gram.density_pull ..).symm

lemma density_pullWithin (g : Riemannian Y) (f : X → Y) (s : Set X) :
    (g.pullWithin f s).density n = (g.density n).pullWithin f s := by
  funext x e
  change ((g (f x)).pull (diffWithin f s x)).density e = (g (f x)).density ((diffWithin f s x).comp e)
  exact Gram.density_pull ..

lemma ratio_density (hn : Module.finrank ℝ E = n) (g h : Riemannian X) :
    (g.density n).ratio (h.density n) = g.relativeDensity h := by
  subst n
  funext x
  exact (div_eq_inv_mul ..).symm

lemma SmoothMetricOn.relativeDensity_pos [FiniteDimensional ℝ E] (hg : g.SmoothMetricOn r s)
    (hh : h.SmoothMetricOn r s) (hx : x ∈ s) :
    0 < g.relativeDensity h x :=
  (Bundle.is_gram (hg x hx)).rel_pos (Bundle.is_gram (hh x hx))

lemma SmoothMetricOn.relativeDensity_self [FiniteDimensional ℝ E] (hg : g.SmoothMetricOn r s)
    (hx : x ∈ s) :
    g.relativeDensity g x = 1 := (Bundle.is_gram (hg x hx)).rel_self

variable [MeasurableSpace X]

lemma volume_density (hn : Module.finrank ℝ E = n) (g : Riemannian X) :
    (g.density n).volume = g.volumeMeasure := by subst n; rfl

lemma volumeMeasure_restrict_congr (hs : MeasurableSet s) (he : EqOn g h s) :
    g.volumeMeasure.restrict s = h.volumeMeasure.restrict s :=
  Density.volume_restrict_congr hs fun _ hx => congrArg Gram.density (he hx)

end Riemannian

end Yamabe.Manifolds

end

end

end OAI
