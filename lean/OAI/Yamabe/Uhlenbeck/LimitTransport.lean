module

public import OAI.Yamabe.Uhlenbeck.ConcentrationThreshold
public import OAI.Yamabe.Uhlenbeck.LimitFrames
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.Isometries
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.DensityCompactSet
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.Convergence
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Monopole.DualityActionLaws
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.CombinedLift
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.EquationLocal
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.EquationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigSlice
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Uhlenbeck.LocalCompactness
import OAI.Yamabe.Uhlenbeck.Extension

namespace OAI

/-!
# local limiting frames for small anti-self-dual energy

This transports both local estimates to manifolds. The local estimates of
`LocalCompactness` apply on balls in E4 (possibly punctured) with the background
rotation bundle trivialized and the solder normalized to identity at the
center of the problem. We choose such coordinates and frames, show the
hypotheses (including energy smallness) transform correctly, and transport
the output frames back. The conclusions are in the frame condition of
`ContractionData`, i.e., exhibiting gauges usable to build a smooth extension.
Here the gauges and configuration bundles must project to the prescribed
data on the rotation side.
-/

noncomputable section

namespace Yamabe.Uhlenbeck.Compactness.GlobalLimit

open Manifolds Monopole Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-!
## Normalizing coordinates

Given an invertible solder value at an interior point of a manifold, choose
an inverse chart centered there so its derivative is the inverse of that value.
-/

section

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤]

section
variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤]

private theorem la_punct {f : X → Y} {a : X} (h : LocalDiffeomorphismAt ⊤ f a) :
    Tendsto f (𝓝[≠] a) (𝓝[≠] (f a)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  obtain ⟨g, h⟩ := h
  filter_upwards [h.left.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hne he
  exact hne ((hb.symm.trans (congrArg g he)).trans h.eq)

end

private theorem la_back [Unparameterized Y] {x : Y} (hx : Inside x) :
    LocalDiffeomorphismAt ⊤ (inverseCoord x) (coord x x) := by
  have h : LocalInverseAt ⊤ (coord x) (inverseCoord x) x :=
    { smoothAt := smoothAt_coord_self x
      inv_smoothAt := (smoothWithin_inverseCoord x).smoothAt hx
      left := mem_of_superset (chartSource_mem x) fun _ ↦ inverseCoord_coord_plain
      right := mem_of_superset hx fun _ ↦ coord_inverseCoord }
  exact h.symm.localDiffeomorphismAt

private theorem la_shift (a b : F) :
    LocalDiffeomorphismAt ⊤ (fun v => v + a) b :=
  ⟨fun v => v - a,
    SmoothAt.of_contDiff (contDiff_id.add contDiff_const),
    SmoothAt.of_contDiff (contDiff_id.sub contDiff_const),
    Eventually.of_forall fun _ => add_sub_cancel_right ..,
    Eventually.of_forall fun _ => sub_add_cancel ..⟩

/-- Choose an inverse chart at `x` taking the given solder value to identity. -/
private theorem norm_chart [Unparameterized Y] {x : Y} (hx : Inside x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {θ : F →L[ℝ] V} (hθ : θ.IsInvertible) :
    ∃ f : V → Y, f 0 = x ∧ LocalDiffeomorphismAt ⊤ f 0 ∧ θ.comp (Manifolds.diff f 0) = .id ℝ V := by
  obtain ⟨e, rfl⟩ := hθ
  let a : V → F := fun v => e.symm v + coord x x
  have ha : LocalDiffeomorphismAt ⊤ a 0 := (la_shift (coord x x) _).comp (.cle e.symm)
  have hzero : a 0 = coord x x := by simp [a]
  have hx' : LocalDiffeomorphismAt ⊤ (inverseCoord x) (a 0) := hzero ▸ la_back hx
  refine ⟨inverseCoord x ∘ a, ?_, hx'.comp ha, ?_⟩
  · rw [Function.comp_apply, hzero, inverseCoord_coord_self]
  · have hd : Manifolds.diff a 0 = (e.symm : V →L[ℝ] F) := by
      rw [diff_selfModel]
      exact (e.symm.hasFDerivAt.add_const _).fderiv
    rw [diff_comp (hx'.smoothAt.of_le le_top) (ha.smoothAt.of_le le_top),
        hzero, ← diffWithin_of_mem _ hx, diffWithin_inverseCoord_self, hd]
    ext v
    exact e.apply_symm_apply v

end

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
variable {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)} {C : ℝ}

/-!
## Solution packets for global compactness

Group inputs to the various transformations. There are two open sets:
the larger supports the equation coefficients, the smaller also
the solution. Thus all geometry remains smooth near the boundary points
of interest, while the solution itself may need regularization across them.
-/

/-- Raw data for an augmented equation and solution. -/
public structure EquationSolution (X : Type) [TopologicalSpace X] [Space X] {E : Type} [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Type) where
  q : AugmentedEquation X W
  B : Bundle X SpinGaugeGroup
  z : Configuration X
  y : X → W

namespace EquationSolution
variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

/-- Validity on opens s (coefficients) and u (solution). -/
public structure BoundedSolutionOn (d : EquationSolution X W)
    (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (C : ℝ)
    (s u : Set X) : Prop where
  so : IsOpen s
  uo : IsOpen u
  sub : u ⊆ s
  rot : d.B.rotationBundle.RegularOn ⊤ s
  coeff : d.q.RegularBackgroundOn d.B.rotationBundle ρ s
  sol : d.q.Solves d.B ρ d.z d.y u
  zv : ∀ x ∈ u, ‖d.z.v x‖ ≤ C
  yv : ∀ x ∈ u, ‖d.y x‖ ≤ C

public abbrev lim (d : EquationSolution X W) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)) (u : Set X)
    (x : X) : Prop :=
  AugmentedLimitFrame d.B ρ d.z d.y u x

private abbrev density (d : EquationSolution X W) (x : X) : ℝ := ‖d.q.Fminus d.B d.z.A x‖ ^ 2
private abbrev g (d : EquationSolution X W) : Riemannian X := d.q.metric

public abbrev en [MeasurableSpace X] (d : EquationSolution X W) : Set X → ℝ :=
  energy d.q.toEquation d.B d.z

/-- Restrict all data to a parameter slice. -/
@[expose] public def slice {L : Type} [TopologicalSpace L] (d : EquationSolution (Param L × X) W)
    (p : Param L) : EquationSolution X W where
  q := d.q.slice p
  B := d.B.pull (Prod.mk p)
  z := d.z ∘ Prod.mk p
  y := d.y ∘ Prod.mk p

/-- A map preserving densities, for changing variables. -/
private structure Compare {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : EquationSolution X W) (u : Set X) (e : EquationSolution Y W) (v : Set Y) (f : X → Y) : Prop where
  sm : SmoothOn ⊤ f u
  dim : Module.finrank ℝ E = Module.finrank ℝ F
  maps : MapsTo f u v
  inj : InjOn f u
  dens : ∀ x ∈ u, d.density x = e.density (f x)
  metric : ∀ x ∈ u, d.g x = (e.g (f x)).pull (diff f x)

end EquationSolution

/-!
## Energies

Lemmas on compact-set energies of solution packets, including for slices
of a continuously parameterized packet. The `Compare` certificate
(found later by covariance) is what we use to compare energies under
coordinate and frame changes.
-/

section

section continuity
variable {X E : Type} [TopologicalSpace X] [Space X] {B : Bundle X SpinGaugeGroup} {u : Set X}

variable [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [RegularModel X ⊤]

private theorem density_continuous {q : Equation X} {z : Configuration X}
    (hu : IsOpen u) (hB : B.RegularOn ⊤ u) (hq : q.RegularBackgroundOn B.rotationBundle u) (hz : B.SmoothConfigOn ⊤ z u) :
    ContinuousOn (fun x => ‖q.Fminus B z.A x‖ ^ 2) u := by
  have hw : B.antiSelfDualForms.SmoothSectionOn ⊤ (q.FminusWithin B z.A u) u :=
    fun x hx => Equation.vw_FminusWithin hx (uniqueDiffOnLeaves_of_isOpen hu) (hB x hx) (hq.solder x hx)
      (hz x hx).A
  have h : B.antiSelfDualForms.SmoothSectionOn ⊤ (q.Fminus B z.A) u :=
    hw.congr fun _ hx => (Equation.FminusWithin_eq_Fminus (hu.mem_nhds hx)).symm
  exact (h.continuous_norm (B.isometric_push SpinGaugeGroup.norm_antiSelfDual)).pow _

private theorem EquationSolution.BoundedSolutionOn.geom {d : EquationSolution X W} {s : Set X}
    (h : d.BoundedSolutionOn ρ C s u) :
    d.g.SmoothMetricOn ⊤ u :=
  (h.coeff.mono h.uo h.sub).equation.metric (h.rot.mono h.sub) (uniqueDiffOnLeaves_of_isOpen h.uo)

end continuity

venues X E
venues Y F

private theorem density_integrable {q : Equation X} {B : Bundle X SpinGaugeGroup}
    {z : Configuration X} {u : Set X}
    (hu : IsOpen u) (hB : B.RegularOn ⊤ u) (hq : q.RegularBackgroundOn B.rotationBundle u) (hz : B.SmoothConfigOn ⊤ z u)
    {K : Set X} (hK : IsCompact K) (hKu : K ⊆ u) :
    IntegrableOn (fun x => ‖q.Fminus B z.A x‖ ^ 2) K q.metric.volumeMeasure := by
  have hc := density_continuous hu hB hq hz
  have hg := hq.metric (hB.push SpinGaugeGroup.rot) (uniqueDiffOnLeaves_of_isOpen hu)
  exact integrableOn_of_continuousOn_compact (hc.mono hKu) hK
    (Riemannian.SmoothMetricOn.volumeMeasure_lt_top (hg.mono hKu) hK).ne

public theorem energy_mono {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
    {u : Set X}
    (hu : IsOpen u) (hB : B.RegularOn ⊤ u) (hq : q.RegularBackgroundOn B.rotationBundle u) (hz : B.SmoothConfigOn ⊤ z u)
    {K L : Set X} (hL : IsCompact L) (hLu : L ⊆ u)
    (hKL : K ⊆ L) :
    energy q B z K ≤ energy q B z L :=
  setIntegral_mono_set (density_integrable hu hB hq hz hL hLu)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hKL)

namespace EquationSolution

section slices
variable {T : Type} [TopologicalSpace T]
  {d : EquationSolution (Param T × X) W} {s u : Set (Param T × X)}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem BoundedSolutionOn.slice (h : d.BoundedSolutionOn ρ C s u) (p : Param T) :
    (d.slice p).BoundedSolutionOn ρ C (Prod.mk p ⁻¹' s) (Prod.mk p ⁻¹' u) where
  so := h.so.preimage (by fun_prop)
  uo := h.uo.preimage (by fun_prop)
  sub := preimage_mono h.sub
  rot := h.rot.pull (smoothOn_const.prodMk smoothOn_id) (mapsTo_preimage ..)
  coeff := h.coeff.slice h.so h.rot p
  sol := h.sol.slice h.uo (h.coeff.mono h.uo h.sub) p
  zv _ hx := h.zv _ hx
  yv _ hx := h.yv _ hx

variable (d)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ
    E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem density_slice (p : Param T) (x : X) :
    (d.slice p).density x = d.density (p, x) :=
  congrArg (fun a => ‖a‖ ^ 2) (Equation.FminusWithin_slice d.q.toEquation d.B d.z.A univ p x).symm

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ
    E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] in
private theorem en_slice (p : Param T) (K : Set X) :
    (d.slice p).en K =
      ∫ x in K, d.density (p, x) ∂(Riemannian.volumeMeasure (X := X) (d.g ∘ Prod.mk p)) :=
  integral_congr_ae (Eventually.of_forall (d.density_slice p))

end slices

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ
    E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
private theorem Compare.slice {T : Type} [TopologicalSpace T]
    {d : EquationSolution (Param T × X) W} {u}
    {e : EquationSolution (Param T × Y) W} {v}
    {f : X → Y}
    (h : d.Compare u e v (Prod.map id f)) (p : Param T) :
    (d.slice p).Compare (Prod.mk p ⁻¹' u) (e.slice p) (Prod.mk p ⁻¹' v) f := by
  have dd (x : X) : Manifolds.diff (Prod.map id f) (p, x) = Manifolds.diff f x := by
    rw [diff_param]
    rfl
  refine ⟨?_, h.dim, fun _ hx => h.maps hx, ?_, ?_, ?_⟩
  · exact (h.sm.comp (smoothOn_const.prodMk smoothOn_id) (mapsTo_preimage ..)).snd
  · intro x hx y hy hxy
    have hxy' : Prod.map id f (p, x) = Prod.map id f (p, y) := Prod.ext rfl hxy
    exact congrArg Prod.snd (h.inj hx hy hxy')
  · intro x hx
    rw [density_slice, density_slice]
    exact h.dens _ hx
  · intro x hx
    rw [← dd x]
    exact h.metric _ hx

variable {d : EquationSolution X W} {s u : Set X}

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] in
private theorem Compare.en_image
    (hu : IsOpen u)
    {e : EquationSolution Y W} {v : Set Y}
    {f : X → Y} (h : d.Compare u e v f)
    {K : Set X} (hK : IsCompact K) (hKu : K ⊆ u) :
    e.en (f '' K) = d.en K := by
  have hc : ChangeOfVariables d.g.volumeMeasure e.g.volumeMeasure f u (fun _ => 1) := by
    refine Riemannian.cov_isometry h.dim (uniqueDiffOnLeaves_of_isOpen hu) hu.measurableSet
      (h.sm.of_le le_top) h.inj (fun x hx => ?_)
    change d.g x = (e.g (f x)).pull (diffWithin f u x)
    rw [diffWithin_of_mem _ (hu.mem_nhds hx)]
    exact h.metric x hx
  calc
    _ = ∫ x in K, (1 : ℝ) • e.density (f x) ∂d.g.volumeMeasure :=
      (hc.mono hKu hK.measurableSet).integral_image e.density
    _ = d.en K :=
      setIntegral_congr_fun hK.measurableSet fun x hx =>
        (one_smul ℝ _).trans (h.dens x (hKu hx)).symm

public theorem BoundedSolutionOn.en_add (h : d.BoundedSolutionOn ρ C s u)
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) (hKu : K ⊆ u) (hLu : L ⊆ u)
    (hd : Disjoint K L) : d.en (K ∪ L) = d.en K + d.en L := by
  have hq := (h.coeff.mono h.uo h.sub).equation
  exact setIntegral_union hd hL.measurableSet
    (density_integrable h.uo h.sol.b hq h.sol.conf hK hKu)
    (density_integrable h.uo h.sol.b hq h.sol.conf hL hLu)

private theorem BoundedSolutionOn.en_mono (h : d.BoundedSolutionOn ρ C s u)
    {K L : Set X} (hL : IsCompact L) (hLu : L ⊆ u)
    (hKL : K ⊆ L) : d.en K ≤ d.en L := by
  exact energy_mono h.uo h.sol.b (h.coeff.mono h.uo h.sub).equation h.sol.conf
    hL hLu hKL

public theorem BoundedSolutionOn.en_tendsto {I : Type} {l : Filter I}
    {d : EquationSolution (FilterLimit l × X) W} {s u} (h : d.BoundedSolutionOn ρ C s u)
    {K : Set X} (hK : IsCompact K) (hKu : K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' u) :
    Tendsto (fun i => (d.slice (FilterLimit.at i)).en K) l (𝓝 ((d.slice FilterLimit.limitPoint).en K)) := by
  have hc : ContinuousOn d.density u :=
    density_continuous h.uo h.sol.b (h.coeff.mono h.uo h.sub).equation h.sol.conf
  have ht := Riemannian.continuousAt_setIntegral h.uo h.geom hc hK hKu
  simp only [en_slice]
  exact ht.tendsto.comp FilterLimit.tendsto_at

end EquationSolution

end

/-!
## Transport to a normalized chart

We pull everything back along a chart, then trivialize the rotation bundle
and transport the packet by the corresponding bundle isomorphism. This is
done on general Manifolds manifolds (including parameter families as foliated
spaces) so that, in particular, energy density is pulled back as an actual
scalar on an entire parameterized open. That way we apply the same procedure
for both concentration-compactness and removal of point singularities.
-/

namespace EquationSolution

section pull
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

private def pull (e : EquationSolution Y W) (f : X → Y) : EquationSolution X W where
  q := e.q.pull f
  B := e.B.pull f
  z := e.z.pull f
  y := e.y ∘ f

variable {e : EquationSolution Y W} {t v : Set Y} {s u : Set X} {f : X → Y}

private theorem good_pull (he : e.BoundedSolutionOn ρ C t v)
    (hs : IsOpen s) (hu : IsOpen u) (hsub : u ⊆ s)
    (hf : SmoothOn ⊤ f s) (hm : MapsTo f s t) (hn : MapsTo f u v)
    (hd : ∀ x ∈ s, (Manifolds.diff f x).IsInvertible) :
    (e.pull f).BoundedSolutionOn ρ C s u where
  so := hs
  uo := hu
  sub := hsub
  rot := he.rot.pull hf hm
  coeff := he.coeff.pull hs he.so he.rot hf hm hd
  sol := he.sol.pull hu he.uo (he.coeff.mono he.uo he.sub) (hf.mono hsub)
    hn (fun _ hx => hd _ (hsub hx))
  zv _ hx := he.zv _ (hn hx)
  yv _ hx := he.yv _ (hn hx)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
private theorem compare_pull (he : e.BoundedSolutionOn ρ C t v) (hu : IsOpen u)
    (hf : SmoothOn ⊤ f u) (hn : MapsTo f u v) (hi : InjOn f u)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hd : ∀ x ∈ u, (Manifolds.diff f x).IsInvertible) :
    (e.pull f).Compare u e v f where
  sm := hf
  maps := hn
  dim := hdim
  inj := hi
  metric x _ :=
    congrFun (Equation.metric_pullW (q := e.q.toEquation) (f := f) (s := univ)) x
  dens x hx := by
    have hy := he.uo.mem_nhds (hn hx)
    exact congrArg (fun a => ‖a‖ ^ 2) <|
      Equation.FminusWithin_pullW (q := e.q.toEquation) (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
        ((hf.smoothAt (hu.mem_nhds hx)).of_le le_top) (mapsTo_univ ..) (hd x hx)
        ((he.sol.b.regularAt hy).of_le le_top) ((he.sol.conf.smoothConfigAt hy).A.of_le le_top)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
private theorem compose_inv {g : Y → X} {b} (h : LocalInverseAt ⊤ g f b)
    (z : Configuration Y) :
    (z.pull f).pull g b = z b := by
  calc
    _ = z.pull (f ∘ g) b :=
      (Configuration.pullW_comp (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ
        (h.inv_smoothAt.of_le le_top) (h.smoothAt.of_le le_top) (mapsTo_univ ..) z).symm
    _ = z.pull id b :=
      Configuration.pullW_congr (mem_univ _) (h.left.filter_mono nhdsWithin_le_nhds) rfl
    _ = z b := congrFun (Configuration.pull_id _) _

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
/-- Descend frame convergence through a local coordinate map. -/
private theorem lim_of_pull {a : X} (hf : LocalDiffeomorphismAt ⊤ f a) (hs : s ∈ 𝓝 a)
    (hl : (e.pull f).lim ρ (s ∩ f ⁻¹' v) a) :
    e.lim ρ v (f a) := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨k, z', y', hz, hy, hl⟩ := hl
  refine ⟨k ∘ g, z'.pull g, y' ∘ g, ?_, hy.comp_of_eq hg.inv_smoothAt hg.eq, ?_⟩
  · have hz' : (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ z' (g (f a)) := hg.eq.symm ▸ hz
    exact hz'.pull (hg.inv_smoothAt.of_le le_top) Bundle.regularAt_one
  have hg' : Tendsto g (𝓝[v] (f a)) (𝓝 a) := by
    simpa only [hg.eq] using hg.inv_smoothAt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := v))
  have he : ∀ᶠ b in 𝓝[v] (f a), LocalInverseAt ⊤ g f b :=
    hg.symm.eventually.filter_mono nhdsWithin_le_nhds
  have ht : Tendsto g (𝓝[v] (f a)) (𝓝[s ∩ f ⁻¹' v] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hg', ?_⟩
    filter_upwards [hg' hs, self_mem_nhdsWithin, he] with b hb hv hb'
    exact ⟨hb, show f (g b) ∈ v by rwa [hb'.eq]⟩
  filter_upwards [ht.eventually hl, he] with b hb h
  obtain ⟨hk, hr, hz', hy'⟩ := hb
  change (e.B.pull f).SmoothBundleMapAt 1 ⊤ k (g b) at hk

  -- Bundle isomorphism obtained by transporting k back by g.
  have hk' : e.B.SmoothBundleMapAt 1 ⊤ (k ∘ g) b := by
    have H : SmoothAt ⊤ (fun q => 1⁻¹ * k (g q) * e.B.frame (f (g b)) (f (g q))) b :=
      hk.pull h.smoothAt
    change SmoothAt ⊤ (fun q => 1⁻¹ * k (g q) * e.B.frame b q) b
    apply H.congr_of_eventuallyEq
    filter_upwards [h.left] with q hq
    rw [h.eq, hq]

  refine ⟨hk', ?_, ?_, ?_⟩
  · change SpinGaugeGroup.rot (k (g b)) = (e.B.rotationBundle.frame (f a) (f (g b)))⁻¹ at hr
    rwa [h.eq] at hr
  · -- Compare configurations after pulling forward to the chart again.
    let w := e.B.act 1 (k ∘ g) e.z
    change w b = z'.pull g b
    have hk'' : e.B.SmoothBundleMapAt 1 ⊤ (k ∘ g) (f (g b)) := by rwa [h.eq]
    have hw : w.pull f (g b) = z' (g b) := calc
      _ = (e.B.pull f).act 1 ((k ∘ g) ∘ f) (e.z.pull f) (g b) :=
        Bundle.pullWithin_actWithin (mem_univ _) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (h.inv_smoothAt.of_le le_top)
          (mapsTo_univ ..) (hk''.of_le le_top) e.z
      _ = (e.B.pull f).act 1 k (e.z.pull f) (g b) :=
        Bundle.actWithin_congr (mem_univ _)
          (show ((k ∘ g) ∘ f) =ᶠ[𝓝[univ] (g b)] k from
            (h.right.filter_mono nhdsWithin_le_nhds).mono fun _ hq => congrArg k hq) rfl
      _ = _ := hz'
    exact (compose_inv h w).symm.trans (Configuration.pullW_eq _ _ hw)
  · change ρ (k (g b)) (e.y (f (g b))) = y' (g b) at hy'
    rwa [h.eq] at hy'

end pull

section trivialize
variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]

private def changeFrame (e : EquationSolution X W) (ρ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (D : Bundle X SpinGaugeGroup) (k : X → SpinGaugeGroup) : EquationSolution X W where
  q := e.q.frame e.B.rotationBundle D.rotationBundle ρ (SpinGaugeGroup.rot ∘ k)
  B := D
  z := e.B.act D k e.z
  y x := ρ (k x) (e.y x)

variable {e : EquationSolution X W} {s u : Set X} {a : X}
  {D : Bundle X SpinGaugeGroup} {k : X → SpinGaugeGroup}

private theorem good_changeFrame (he : e.BoundedSolutionOn ρ C s u)
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (hd : D.rotationBundle.RegularOn ⊤ s) (hD : D.RegularOn ⊤ u)
    (hr : e.B.rotationBundle.SmoothBundleMapOn D.rotationBundle ⊤ (SpinGaugeGroup.rot ∘ k) s)
    (hk : e.B.SmoothBundleMapOn D ⊤ k u) :
    (e.changeFrame ρ D k).BoundedSolutionOn ρ C s u where
  so := he.so
  uo := he.uo
  sub := he.sub
  rot := hd
  coeff := he.coeff.frame he.so he.rot hd hr
  sol := he.sol.frame he.uo (he.coeff.mono he.uo he.sub) hD hk
  zv x hx := calc
    ‖SpinGaugeGroup.pos (k x) (e.z.v x)‖ = ‖e.z.v x‖ := SpinGaugeGroup.norm_pos _ _
    _ ≤ C := he.zv x hx
  yv x hx := (orth (k x) (e.y x)).trans_le (he.yv x hx)

omit [FiniteDimensional ℝ E] in
private theorem density_changeFrame (he : e.BoundedSolutionOn ρ C s u)
    (hD : D.RegularOn ⊤ u) (hk : e.B.SmoothBundleMapOn D ⊤ k u) :
    ∀ x ∈ u, (e.changeFrame ρ D k).density x = e.density x := by
  intro x hx
  have hu := he.uo.mem_nhds hx
  have hf := Equation.FminusWithin_gaugeW (q := e.q.toEquation) (r := (e.changeFrame ρ D k).q.toEquation)
    (mem_univ _) uniqueDiffOnLeaves_univ rfl ((he.sol.b.regularAt hu).of_le le_top)
    ((hD.regularAt hu).of_le le_top) ((hk.smoothBundleMapAt hu).of_le le_top)
    ((he.sol.conf.smoothConfigAt hu).A.of_le le_top)
  exact congrArg (· ^ 2) ((congrArg norm hf).trans (SpinGaugeGroup.norm_antiSelfDual ..))

omit [FiniteDimensional ℝ E] in
private theorem lim_of_changeFrame (he : e.BoundedSolutionOn ρ C s u)
    (hD : D.RegularOn ⊤ u) (hk : e.B.SmoothBundleMapOn D ⊤ k u)
    (hd : D.rotationBundle = 1) (hr : SpinGaugeGroup.rot ∘ k = (e.B.rotationBundle.frame a)⁻¹)
    (hl : (e.changeFrame ρ D k).lim ρ u a) :
    e.lim ρ u a := by
  obtain ⟨l, z', y', hz, hy, h⟩ := hl
  refine ⟨l * k, z', y', hz, hy, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with x h₁ hx
  obtain ⟨hl, hr', hz', hy'⟩ := h₁
  change D.SmoothBundleMapAt 1 ⊤ l x at hl
  have hu := he.uo.mem_nhds hx
  refine ⟨hl.mul (hk.smoothBundleMapAt hu), ?_, ?_, ?_⟩
  · change SpinGaugeGroup.rot (l x) = (D.rotationBundle.frame a x)⁻¹ at hr'
    rw [hd, Bundle.frame_one, inv_one] at hr'
    rw [Pi.mul_apply, map_mul, hr', one_mul]
    exact congrFun hr x
  · exact (Bundle.actWithin_mul (mem_univ _) uniqueDiffOnLeaves_univ
      ((he.sol.b.regularAt hu).of_le le_top)
      ((hD.regularAt hu).of_le le_top)
      Bundle.regularWithin_one ((hk.smoothBundleMapAt hu).of_le le_top) (hl.of_le le_top) e.z).trans hz'
  · rw [Pi.mul_apply, map_mul]
    exact hy'

/-- Trivialize the rotation bundle using its frame at the chart center.
The rotation map (`SpinGaugeGroup.rot ∘ k`) extends smoothly on the larger open set;
only the combined bundle and lifted transformation need to be restricted
to the smaller solution domain for regularity. -/
private theorem trivialize (he : e.BoundedSolutionOn ρ C s u)
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (ha : a ∈ s) (hfr : e.B.rotationBundle.SmoothFrameOn ⊤ (e.B.rotationBundle.frame a) s) :
    ∃ d : EquationSolution X W,
      d.BoundedSolutionOn ρ C s u ∧ d.B.rotationBundle = 1 ∧ d.q.solderForm a = e.q.solderForm a ∧
      d.g = e.g ∧ (∀ x ∈ u, d.density x = e.density x) ∧
      (d.lim ρ u a → e.lim ρ u a) := by
  let k := SpinGaugeGroup.split ∘ (e.B.rotationBundle.frame a)⁻¹
  let D := e.B.fit 1 k
  have hd : D.rotationBundle = 1 := Bundle.rotationBundle_fit ..
  have hr : SpinGaugeGroup.rot ∘ k = (e.B.rotationBundle.frame a)⁻¹ :=
    funext fun _ => SpinGaugeGroup.rot_split _
  have hr' : e.B.rotationBundle.SmoothBundleMapOn 1 ⊤ (SpinGaugeGroup.rot ∘ k) s := by
    rw [hr]
    exact hfr.smoothBundleMapOn.inv
  have hD : D.RegularOn ⊤ u :=
    he.sol.b.fit Bundle.regularOn_one (hr'.mono he.sub)
  have hk : e.B.SmoothBundleMapOn D ⊤ k u :=
    (hr'.mono he.sub).fit he.sol.b Bundle.regularOn_one
  have hg : (e.changeFrame ρ D k).BoundedSolutionOn ρ C s u :=
    good_changeFrame he orth (by rw [hd]; exact Bundle.regularOn_one)
      hD (by rwa [hd]) hk
  refine ⟨_, hg, hd, ?_, ?_, density_changeFrame he hD hk,
    lim_of_changeFrame he hD hk hd hr⟩
  · change (OrthogonalAction.rot SO4 E4 ((SpinGaugeGroup.rot ∘ k) a)).toContinuousLinearMap.comp _ = _
    rw [hr, Pi.inv_apply, he.rot.self ha, inv_one, map_one]
    rfl
  · exact Equation.metric_frameW (q := e.q.toEquation) (P := e.B.rotationBundle) (Q := D.rotationBundle)
      (a := SpinGaugeGroup.rot ∘ k) (s := univ)

end trivialize

section Normalize
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]

private theorem BoundedSolutionOn.normalize
    {e : EquationSolution Y W} {t v} (he : e.BoundedSolutionOn ρ C t v)
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    {f : X → Y} {a : X} (ha : f a ∈ t) (hf : LocalDiffeomorphismAt ⊤ f a)
    (hn : (e.q.solderForm (f a)).comp (Manifolds.diff f a) = .id ℝ E4) :
    ∃ (d : EquationSolution X W) (s : Set X),
      a ∈ s ∧ InjOn f s ∧ MapsTo f s t ∧
      d.BoundedSolutionOn ρ C s (s ∩ f ⁻¹' v) ∧
      d.B.rotationBundle = 1 ∧ d.q.solderForm a = .id ℝ E4 ∧
      d.Compare (s ∩ f ⁻¹' v) e v f ∧
      (d.lim ρ (s ∩ f ⁻¹' v) a → e.lim ρ v (f a)) := by
  -- Pick the chart neighborhood small enough also for the chosen frame.
  obtain ⟨r, hr, hfr⟩ := (he.rot.regularAt (he.so.mem_nhds ha)).exists_smoothFrameOn_frame
  obtain ⟨g, hg⟩ := hf
  obtain ⟨s, hs, hso, has⟩ := mem_nhds_iff.mp (inter_mem
    (hg.localDiffeomorphismAt.continuousAt (inter_mem (he.so.mem_nhds ha) hr)) hg.eventually)
  have hf' : ∀ x ∈ s, LocalInverseAt ⊤ f g x := fun _ hx => (hs hx).2
  have hsm : SmoothOn ⊤ f s := fun _ hx => (hf' _ hx).smoothAt.smoothWithin
  have hd : ∀ x ∈ s, (Manifolds.diff f x).IsInvertible :=
    fun _ hx => ⟨((hf' _ hx).localDiffeomorphismAt.of_le le_top).diffEquiv, rfl⟩
  have hi : InjOn f s :=
    (show LeftInvOn g f s from fun _ hx => (hf' _ hx).eq).injOn
  have hm : MapsTo f s t := fun _ hx => (hs hx).1.1
  let u := s ∩ f ⁻¹' v
  have hu : IsOpen u :=
    hsm.continuousOn.isOpen_inter_preimage hso he.uo
  have hn' : MapsTo f u v := fun _ hx => hx.2

  -- Pull then change frame.
  have hp := good_pull he hso hu inter_subset_left hsm hm hn' hd
  have hc := compare_pull he hu (hsm.mono inter_subset_left) hn'
    (hi.mono inter_subset_left)
    (hg.localDiffeomorphismAt.of_le le_top).diffEquiv.toLinearEquiv.finrank_eq
    (fun _ hx => hd _ hx.1)
  have hfr' : (e.pull f).B.rotationBundle.SmoothFrameOn ⊤ ((e.pull f).B.rotationBundle.frame a) s :=
    hfr.pull hsm fun _ hx => (hs hx).1.2
  obtain ⟨d, hgood, hrot, hθ, hmet, hdens, hl⟩ :=
    trivialize hp orth has hfr'
  refine ⟨d, s, has, hi, hm, hgood, hrot, hθ.trans hn, ?_, ?_⟩
  · exact ⟨hc.sm, hc.dim, hc.maps, hc.inj,
      fun x hx => (hdens x hx).trans (hc.dens x hx),
      fun x hx => (congrFun hmet x).trans (hc.metric x hx)⟩
  · intro hlim
    exact lim_of_pull hg.localDiffeomorphismAt (hso.mem_nhds has) (hl hlim)

end Normalize

venues Y F

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] in
private theorem BoundedSolutionOn.chart
    {e : EquationSolution Y W} {t v} (he : e.BoundedSolutionOn ρ C t v)
    {x : Y} (hx : x ∈ t) (hint : Inside x) :
    ∃ f : E4 → Y, f 0 = x ∧ LocalDiffeomorphismAt ⊤ f 0 ∧
      (e.q.solderForm (f 0)).comp (Manifolds.diff f 0) = .id ℝ E4 := by
  have hi : (e.q.solderForm x).IsInvertible :=
    (he.coeff.equation.solder x hx).2.self_of_nhdsWithin (mem_insert ..)
  obtain ⟨f, hf, h, hn⟩ := norm_chart hint hi
  exact ⟨f, hf, h, by rwa [hf]⟩

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] in
private theorem BoundedSolutionOn.family_chart
    {T : Type} [TopologicalSpace T]
    {e : EquationSolution (Param T × Y) W} {t v} (he : e.BoundedSolutionOn ρ C t v)
    {p : Param T} {x : Y} (hx : (p, x) ∈ t) (hint : Inside x) :
    ∃ f : E4 → Y, f 0 = x ∧ LocalDiffeomorphismAt ⊤ f 0 ∧ LocalDiffeomorphismAt ⊤ (Prod.map id f) (p, 0) ∧
      (e.q.solderForm (p, f 0)).comp (Manifolds.diff (Prod.map id f) (p, 0)) = .id ℝ E4 := by
  have hi : (e.q.solderForm (p,x)).IsInvertible :=
    (he.coeff.equation.solder _ hx).2.self_of_nhdsWithin (mem_insert ..)
  obtain ⟨f, hf, h, hn⟩ := norm_chart hint hi
  refine ⟨f, hf, h, LocalDiffeomorphismAt.id.prodMap h, ?_⟩
  rw [hf, diff_param]
  exact hn

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] in
public theorem BoundedSolutionOn.nhdsWithin_neBot
    {e : EquationSolution Y W} {t v} (he : e.BoundedSolutionOn ρ C t v)
    {x : Y} (hx : x ∈ t) (hint : Inside x) :
    (𝓝[≠] x).NeBot := by
  obtain ⟨f, rfl, h, _⟩ := he.chart hx hint
  exact (la_punct h).neBot

end EquationSolution

/-!
## local limiting frames

Both small-energy arguments now reduce to the local theorem, via the
transport and energy lemmas.
-/

open Metric

namespace EquationSolution

venues X E

/-- Inputs to the local theorem on a ball, or a punctured ball.
Comparison map transports the energy bound. -/
private theorem cell
    {e : EquationSolution X W} {v}
    {d : EquationSolution E4 W} {s u} (hd : d.BoundedSolutionOn ρ C s u)
    (hr : d.B.rotationBundle = 1)
    {f} (hcmp : d.Compare u e v f)
    {b : Set E4} (hbu : b ⊆ u) (hb : IsOpen b)
    {N : Set X} (hf : MapsTo f b N)
    (henergy : ∀ K, IsCompact K → K ⊆ v ∩ N → e.en K ≤ ε ρ) :
    LocalCompactness.SmallEnergySolution ρ (ε ρ) C d.q d.B d.z d.y b := by
  refine ⟨hr, hd.sol.mono hb hbu, fun x hx => hd.zv x (hbu hx),
    fun x hx => hd.yv x (hbu hx), ?_⟩
  intro K hK hKb
  have hKu := hKb.trans hbu
  change d.en K ≤ _
  rw [← hcmp.en_image hd.uo hK hKu]
  refine henergy _ (hK.image_of_continuousOn (hcmp.sm.continuousOn.mono hKu)) ?_
  rintro _ ⟨x, hxK, rfl⟩
  exact ⟨hcmp.maps (hKu hxK), hf (hKb hxK)⟩

/-- Across an isolated puncture, given small energy we have a limiting
frame. Only compact tests in the punctured domain are needed. -/
public theorem BoundedSolutionOn.lim_puncture
    {e : EquationSolution X W} {t v} (he : e.BoundedSolutionOn ρ C t v)
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    {x : X} (hx : x ∈ t) (hint : Inside x)
    (hpunct : x ∉ v) (hv : v ∈ 𝓝[≠] x)
    {N : Set X} (hN : N ∈ 𝓝 x)
    (henergy : ∀ K, IsCompact K → K ⊆ v ∩ N → e.en K ≤ ε ρ) :
    e.lim ρ v x := by
  obtain ⟨f, rfl, hla, hn⟩ := he.chart hx hint
  obtain ⟨d, s, ha, hinj, -, hd, hrot, hθ, hcmp, back⟩ :=
    he.normalize orth hx hla hn
  have hs := hd.so.mem_nhds ha

  -- Find a punctured ball on which to apply the estimates.
  have hnv : insert (f 0) v ∈ 𝓝 (f 0) :=
    insert_mem_nhds_iff.mpr hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (hla.continuousAt (inter_mem hN hnv)))
  have hbu : ball 0 r \ {0} ⊆ s ∩ f ⁻¹' v := by
    intro y hy
    have hy' := hball hy.1
    refine ⟨hy'.1, ?_⟩
    rcases hy'.2.2 with hy0 | hyv
    · exact (hy.2 (hinj hy'.1 ha hy0)).elim
    · exact hyv
  have hcell := cell hd hrot hcmp hbu (isOpen_ball.sdiff isClosed_singleton)
    (fun _ hy => (hball hy.1).2.1) henergy

  obtain ⟨r', z, y, k, hr', -, hz, hy, hg⟩ :=
    (LocalCompactness.estimates ρ).puncture orth hs (hrot ▸ hd.coeff) hθ hr hcell

  apply back
  refine ⟨k, z, y, hz, hy, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr')]
    with p hp hp'
  have hpb : p ∈ ball 0 r' \ {0} := ⟨hp', by rintro rfl; exact hpunct hp.2⟩
  exact ⟨hg.iso.smoothBundleMapAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hpb),
    by rw [hrot, hg.rot]; simp, hg.conf hpb, hg.aux hpb⟩

variable {I : Type} {U : Ultrafilter I}

private theorem eventually_regularSlices
    {s : Set (FilterLimit U.toFilter × E4)} {P : FilterLimit U.toFilter × E4 → Prop} {b : Set E4} {a : E4}
    (hb : b ∈ 𝓝 a)
    (h : ∀ᶠ i in (U : Filter I), ∀ x ∈ b, (FilterLimit.at i, x) ∈ regularSlices s → P (FilterLimit.at i, x)) :
    ∀ᶠ p in 𝓝[regularSlices s] (FilterLimit.limitPoint, a), P p := by
  have he : ∀ᶠ p in 𝓝 (FilterLimit.limitPoint : FilterLimit U.toFilter),
      ∀ x ∈ b, (p, x) ∈ regularSlices s → P (p, x) :=
    FilterLimit.eventually_limitPoint.mpr ⟨by simp, h⟩
  filter_upwards [self_mem_nhdsWithin,
    (continuous_fst.continuousWithinAt.eventually he),
    (continuous_snd.continuousWithinAt.eventually hb)] with p hp h₁ h₂
  exact h₁ p.2 h₂ hp

/-- On the normalized cloud chart, the gauges given at finite parameters
by the local theorem assemble into a gauge witnessing the frame condition.
This just uses that those parameters are isolated. -/
private theorem lim_normal
    {d : EquationSolution (FilterLimit U.toFilter × E4) W} {s} (hd : d.BoundedSolutionOn ρ C s (regularSlices s))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    (ha : (FilterLimit.limitPoint, 0) ∈ s) (hrot : d.B.rotationBundle = 1)
    (hθ : d.q.solderForm (FilterLimit.limitPoint, 0) = .id ℝ E4)
    {r : ℝ} (hr : 0 < r)
    (hcell : ∀ᶠ i in (U : Filter I),
      let e := d.slice (FilterLimit.at i)
      LocalCompactness.SmallEnergySolution ρ (ε ρ) C e.q e.B e.z e.y (ball 0 r)) :
    d.lim ρ (regularSlices s) (FilterLimit.limitPoint, 0) := by
  obtain ⟨r', z, y, k, hr', -, hz, hy, hg⟩ :=
    (LocalCompactness.estimates ρ).cloud U orth (hd.so.mem_nhds ha) (hrot ▸ hd.coeff) hθ hr hcell
  let g : FilterLimit U.toFilter × E4 → SpinGaugeGroup
    | (FilterLimit.limitPoint, _) => 1
    | (FilterLimit.at i, x) => k i x
  refine ⟨g, z, y, hz, hy, ?_⟩
  refine eventually_regularSlices (ball_mem_nhds _ hr') ?_
  filter_upwards [hg] with i hi
  intro x hx _
  have hga : d.B.SmoothBundleMapAt 1 ⊤ g (FilterLimit.at i, x) :=
    ha_cloud (hi.iso.smoothBundleMapAt (isOpen_ball.mem_nhds hx))
  refine ⟨hga, ?_, ?_, hi.aux hx⟩
  · rw [hrot]
    simpa [g] using hi.rot x
  · exact (Bundle.act_slice d.B 1 g d.z (FilterLimit.at i) x).trans (hi.conf hx)

public theorem eventually_slice_subset {X : Type} [TopologicalSpace X]
    {s : Set (FilterLimit U.toFilter × X)} (hs : IsOpen s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' s) :
    ∀ᶠ i in (U : Filter I), K ⊆ Prod.mk (FilterLimit.at i) ⁻¹' regularSlices s := by
  filter_upwards [FilterLimit.eventually_forall_of_isCompact (P := (· ∈ s)) hK
    (fun _ hx => hs.mem_nhds (hKs hx))] with i hi
  exact fun x hx => ⟨hi x hx, FilterLimit.at_ne_limitPoint _⟩

/-- Existence of a limiting frame at any interior point where energy
is small on a compact neighborhood. -/
public theorem BoundedSolutionOn.lim_cloud
    {e : EquationSolution (FilterLimit U.toFilter × X) W} {t} (he : e.BoundedSolutionOn ρ C t (regularSlices t))
    (orth : ∀ k w, ‖ρ k w‖ = ‖w‖)
    {x : X} (hx : (FilterLimit.limitPoint, x) ∈ t) (hint : Inside x)
    {N : Set X} (hNc : IsCompact N) (hNt : N ⊆ Prod.mk FilterLimit.limitPoint ⁻¹' t)
    (hN : N ∈ 𝓝 x)
    (henergy : ∀ᶠ i in (U : Filter I), (e.slice (FilterLimit.at i)).en N ≤ ε ρ) :
    e.lim ρ (regularSlices t) (FilterLimit.limitPoint, x) := by
  obtain ⟨f, rfl, hla, hf, hn⟩ := he.family_chart hx hint
  obtain ⟨d, s, ha, -, hmaps, hd, hrot, hθ, hcmp, back⟩ :=
    he.normalize orth (show Prod.map id f (FilterLimit.limitPoint, 0) ∈ t from hx) hf hn
  have heq : s ∩ (Prod.map id f ⁻¹' regularSlices t) = regularSlices s := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hmaps h.1, h.2⟩⟩
  rw [heq] at hd hcmp back

  -- Find a fixed ball lying in the domain eventually and mapped into N.
  obtain ⟨l, hl, b, hb, hlb⟩ := mem_nhds_prod_iff.mp (hd.so.mem_nhds ha)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hb (hla.continuousAt hN))

  apply back
  apply lim_normal hd orth ha hrot hθ hr
  filter_upwards [FilterLimit.tendsto_at.eventually hl, eventually_slice_subset he.so hNc hNt,
    henergy] with i hi hNi hei
  have hbu : ball 0 r ⊆ Prod.mk (FilterLimit.at i) ⁻¹' regularSlices s :=
    fun _ hy => ⟨hlb ⟨hi, (hball hy).1⟩, FilterLimit.at_ne_limitPoint _⟩
  have hri : (d.slice (FilterLimit.at i)).B.rotationBundle = 1 :=
    congrArg (fun P => P.pull (Prod.mk (FilterLimit.at i))) hrot
  refine cell (hd.slice _) hri (hcmp.slice _) hbu isOpen_ball
    (N := N) (fun _ hy => (hball hy).2) ?_
  intro K hK hKN
  exact ((he.slice _).en_mono hNc hNi (hKN.trans inter_subset_right)).trans hei

end EquationSolution

end Yamabe.Uhlenbeck.Compactness.GlobalLimit

end

end OAI
