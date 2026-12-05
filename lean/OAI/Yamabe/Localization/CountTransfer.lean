module

public import OAI.Yamabe.Localization.GeometryHypotheses
public import OAI.Yamabe.CountTransfer.Hypotheses
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Localization.EquationConstruction
import OAI.Yamabe.Localization.CapReplacement
import OAI.Yamabe.Localization.SurgeryEquations
import OAI.Yamabe.Localization.SignPull
import OAI.Yamabe.Localization.OrbitDistance
import OAI.Yamabe.Localization.GeometricInequalitiesBasic
import OAI.Yamabe.Localization.EnergyEstimate
import OAI.Yamabe.Localization.ExteriorAnnulus
import OAI.Yamabe.Localization.CoreHolonomy
import OAI.Yamabe.Localization.LocalizedEnergy
import OAI.Yamabe.Localization.SeamRestriction
import OAI.Yamabe.Localization.ExteriorLocalization
import OAI.Yamabe.Localization.ClosedLocalization
import OAI.Yamabe.Surgery.Drilling.CoreComplete

/-! The path on the original manifold supplies compatible monopole equations on the exterior and on both closed fillings. Energy and holonomy estimates isolate the solutions used to transfer the degree across surgery. -/

namespace OAI

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace Yamabe.Localization

open Manifolds Monopole TorusCap
open scoped Yamabe.NormedInstances

/-!
## Localized paths of metrics and equations

All data for a surgery comparison, on both closed spaces and exterior.
From `GeometricInput` we construct these at fixed parameters and variable large `R`;
at large enough `R` we obtain the conclusions needed for `CountTransfer.AdmitsTransfer`.
-/

section

/-- Parameters fixed before the large depth parameter `R`. -/
structure LocalizationParameters where
  A : ℝ
  coreModel : Holonomy.CoreModel
  regularCoreModel : coreModel.Regular
  C : ℝ
  L : ℝ
  η : ℝ
  eff : Energy.EstimateConstants A C L η
  t₀ : ℝ
  ht₀ : Real.exp (-t₀) ≤ η

/-- Data to be produced from `GeometricInput` for all sufficiently large R. -/
structure LocalizedPath (k : LocalizationParameters) (R : ℝ) (s : CountTransfer) where
  compatible : s.Compatible
  geometryPath : GeometryPath s.toPairedFillings k.coreModel k.A (HybridGeometry.torsionTolerance k.A) k.C R k.η
  exterior : HybridGeometry s.exterior
  filling : HybridGeometry (s.filling .new)
  capMatching : TerminalCapMatching s.toPairedFillings (geometryPath.b₂ 1) exterior filling
  exteriorBound : exterior.Bound k.A k.C
  fillingBound : filling.Bound k.A k.C
  t : ℝ → ℝ
  small (z : ℝ) : Energy.Small k.η (geometryPath.scale z) k.η (t z)
  initialScale (z : ℝ) : z < 3 / 4 → t z = k.t₀
  finalScale : Real.exp (-(t 1)) ≤ k.η * geometryPath.scale 1
  clamp : s.clamp = fun _ v => Energy.regularOrbitIntegral exterior s.exteriorEquation v - geometryPath.scale 1
  surgeryFamily : SurgeryFamily s geometryPath.toInitialCapMatching exterior filling k.A t

variable {k : LocalizationParameters} {R : ℝ} {s : CountTransfer}

/-- Endpoint geometry on either closed space. -/
def LocalizedPath.endpointGeometry (f : LocalizedPath k R s) : (p : Slope) → HybridGeometry (s.filling p)
  | .old => f.geometryPath.b₂ 1
  | .new => f.filling

theorem eventually_depth {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, Real.exp (-1.01 * R) ≤ δ := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds h)] with R hR h'
  change Real.exp (-R) < δ at h'
  exact le_trans (Real.exp_le_exp.mpr (by linarith : -1.01 * R ≤ -R)) h'.le

end

/-! ## Equations on the exterior and both fillings -/

section

/-- Interpolate the algebraic tolerance near the end of the path on the
pre-surgery manifold, down to the level needed for the endpoint theorem.
The nominal value `exp(-k.t₀)` suffices until the old exceptional corner
has been made standard. -/
theorem retune (k : LocalizationParameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ → ℝ, Smooth ⊤ t ∧ (∀ z, Real.exp (-(t z)) ≤ k.η) ∧
      (∀ z < (3 : ℝ) / 4, t z = k.t₀) ∧ Real.exp (-(t 1)) ≤ k.η * ε := by
  obtain ⟨m, hm, hmk⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (mul_pos k.eff.eta_pos hε))).and (eventually_ge_atTop k.t₀)).exists
  change Real.exp (-m) < k.η * ε at hm
  refine ⟨fun z => k.t₀ + Real.smoothTransition (4 * z - 3) * (m - k.t₀), ?_, ?_, ?_, ?_⟩
  · rw [smooth_iff]
    fun_prop
  · intro z
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) k.ht₀
    exact le_add_of_nonneg_right
      (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hmk))
  · intro z hz
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * z - 3 ≤ 0), zero_mul, add_zero]
  · norm_num
    exact hm.le

/-- Construct a compatible family of monopole equations along the geometric path.
We get compatibly framed rotation bundles on both sides of the cut, for
both slopes. The pre-surgery path has a prescribed cap coframe all along;
the transport of the metric ensures compatibility with this. -/
theorem exists_localizedPath (k : LocalizationParameters) {R : ℝ} {a : PairedFillings} (compatible : a.Compatible)
    (hR : Real.exp (-1.01 * R) ≤ k.η)
    (bp : GeometryPath a k.coreModel k.A (HybridGeometry.torsionTolerance k.A) k.C R k.η) :
    ∃ s : CountTransfer, s.filling .new = a.filling .new ∧ Nonempty (LocalizedPath k R s) := by
  obtain ⟨bE, b₃, ends, boundE, bound₃⟩ :=
    Surgery.Drilling.extend_to_filling a compatible bp.toInitialCapMatching
      ((zero_le_one.trans k.eff.A_one).trans k.eff.A_le) (bp.bound 1)
  obtain ⟨t, ht, htol, hot, finale⟩ := retune k (bp.small 1).1
  obtain ⟨s, rfl, compatible, clamp, ⟨laced⟩⟩ :=
    exists_surgeryFamily compatible bp.toInitialCapMatching ends k.A ht
      (fun q _ v => Energy.regularOrbitIntegral bE q v - bp.scale 1)
  have small (z : ℝ) : Energy.Small k.η (bp.scale z) k.η (t z) :=
    ⟨⟨(bp.small z).1, (bp.small z).2.trans hR⟩, ⟨k.eff.eta_pos.le, le_rfl⟩, htol z⟩
  exact ⟨s, rfl, ⟨⟨compatible, bp, bE, b₃, ends, boundE, bound₃, t, small, hot, finale, clamp, laced⟩⟩⟩

/-- Quantifier order:
* Initial calibration parameters (chosen after the coarse bound A)
* Remaining geometry bounds (pocket model and C)
* Nominal tolerance, geometry slack
* Large depth parameter R
* GeometryPath and equations
-/
theorem eventually_exists_localizedPath {X : MeasuredManifold.{0} (Rn 4)} (h : GeometricInput X) :
    ∃ k : LocalizationParameters, ∀ᶠ R in atTop,
      ∃ s : CountTransfer, s.filling .new = X ∧ Nonempty (LocalizedPath k R s) := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨coreModel, regularCoreModel, C, hC, h⟩ := h (HybridGeometry.torsionTolerance A) ⟨HybridGeometry.torsionTolerance_pos hA, HybridGeometry.torsionTolerance_le_one hA⟩
  obtain ⟨L, hL, η, hη, eff⟩ := Energy.estimate hA hC
  obtain ⟨t₀, ht₀⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds hη)).exists
  change Real.exp (-t₀) < η at ht₀
  let k : LocalizationParameters := { A, coreModel, regularCoreModel, C, L, η, eff, t₀, ht₀ := ht₀.le }
  use k
  filter_upwards [h η ⟨hη, eff.eta_le⟩, eventually_depth hη] with R h hR
  obtain ⟨a, compatible, ha, ⟨bp⟩⟩ := h
  obtain ⟨s, hs, hf⟩ := exists_localizedPath k compatible hR bp
  exact ⟨s, hs.trans ha, hf⟩

end

/-!
## Endpoint geometries
-/

namespace LocalizedPath

variable {k : LocalizationParameters} {R : ℝ} {s : CountTransfer} (f : LocalizedPath k R s)

theorem good (p : Slope) : (f.endpointGeometry p).Regular (s.orientation p) := by
  cases p
  · exact f.geometryPath.good.good 1
  · exact f.capMatching.surgeryData_regular

theorem bound (p : Slope) : (f.endpointGeometry p).Bound k.A k.C := by
  cases p
  · exact f.geometryPath.bound 1
  · exact f.fillingBound

theorem associatedEquation (p : Slope) :
    (f.endpointGeometry p).AssociatedEquation (s.orientation p) (s.rotationBundle p).bundle (s.equation p) k.A (f.t 1) := by
  cases p
  · exact f.surgeryFamily.synth₂
  · exact f.surgeryFamily.synth₃

theorem left (p : Slope) : f.exterior.Matches (f.endpointGeometry p) (s.glue p).left := by
  cases p
  · exact f.capMatching.left₂
  · exact f.capMatching.left₃

theorem right (p : Slope) :
    (drumBase p).Matches (f.endpointGeometry p) (s.glue p).right := by
  cases p
  · exact f.geometryPath.right
  · exact f.capMatching.right₃

theorem tube (p : Slope) :
    ∀ x ∈ (s.glue p).tube.domain, hexBase.MatchesAt (f.endpointGeometry p) (s.glue p).tube.embedding x := by
  cases p
  · exact f.geometryPath.tube
  · exact f.capMatching.tube₃

theorem zero_cap (p : Slope) (z) :
    (f.endpointGeometry p).σ ((s.glue p).right z) = 0 :=
  (f.right p z).σ.symm

theorem zero_tube (p : Slope) :
    ∀ x ∈ (s.glue p).tube.range, (f.endpointGeometry p).σ x = 0 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (f.tube p z hz).σ.symm

theorem zeroE : ∀ x ∈ s.exteriorCollar.range, f.exterior.σ x = 0 := by
  rw [← f.compatible.left_collar .old]
  intro x hx
  exact (f.left .old x).σ.trans (f.zero_tube .old _ ((s.glue .old).left_mem_tube.2 hx))

theorem exteriorAnnulus : Holonomy.ExteriorHolonomy s.exteriorOrientation f.exterior R s.exteriorCollar := by
  rw [← f.compatible.left_collar .old]
  exact Holonomy.ExteriorHolonomy.left (f.compatible.glue .old) (f.compatible.left .old)
    (f.left .old) (f.zero_cap .old) f.geometryPath.annulus

end LocalizedPath

/-!
## Transplanting costs

A local isometry carrying the illuminated region identifies the geometry
costs on that region. Thus we may transplant `Flat` (energy hypotheses for
releasing the guard) across replacing or cutting away a clean standard cap.
-/

section

open MeasureTheory

venue X (Rn 4)
venue Y (Rn 4)

variable {u : Set X} {f : X → Y} {a : HybridGeometry X} {b : HybridGeometry Y}
  {o : Orientation X} {p : Orientation Y}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem la_inv {x} (h : LocalDiffeomorphismAt ⊤ f x) : (diff f x).IsInvertible :=
  ⟨(h.of_le le_top).diffEquiv, rfl⟩

private theorem cov_of_match (hu : IsOpen u)
    (hs : ∀ x ∈ u, SmoothAt ⊤ f x)
    (hi : InjOn f u)
    (hm : ∀ x ∈ u, a.MatchesAt b f x) :
    ChangeOfVariables a.g.volumeMeasure b.g.volumeMeasure f u (fun _ => 1) := by
  refine Riemannian.cov_isometry rfl (uniqueDiffOnLeaves_of_isOpen hu) hu.measurableSet
    (fun x hx => ((hs x hx).of_le le_top).smoothWithin) hi ?_
  intro x hx
  change a.g x = (b.g (f x)).pull (diffWithin f u x)
  rw [diffWithin_of_mem _ (hu.mem_nhds hx)]
  exact (hm x hx).g

/-- Equality of integrals for invariant functions supported on illuminated overlap. -/
theorem integral_match (hu : IsOpen u)
    (hs : ∀ x ∈ u, SmoothAt ⊤ f x)
    (hi : InjOn f u)
    (hm : ∀ x ∈ u, a.MatchesAt b f x)
    (g : X → ℝ) (h : Y → ℝ)
    (hg : ∀ x ∉ u, g x = 0)
    (hh : ∀ y ∉ f '' u, h y = 0)
    (match_fun : ∀ x ∈ u, g x = h (f x)) :
    (∫ x, g x ∂a.g.volumeMeasure) = ∫ y, h y ∂b.g.volumeMeasure := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hh,
    (cov_of_match hu hs hi hm).integral_image]
  exact setIntegral_congr_fun hu.measurableSet fun x hx => by
    simpa only [one_smul] using match_fun x hx

variable [CompactSpace X] [CompactSpace Y]

omit [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem clear_match (hb : b.Regular p) (hu : IsOpen u)
    (hf : ∀ x ∈ u, LocalDiffeomorphismAt ⊤ f x)
    (hm : ∀ x ∈ u, a.MatchesAt b f x)
    {ν C : ℝ} {x} (hx : x ∈ u) {d r : ℝ} :
    b.ControlledAt ν C (f x) d r → a.ControlledAt ν C x d r := by
  rintro (⟨σ, hd⟩ | ⟨σ, hd⟩)
  · have hσ := (hm x hx).σ.trans σ
    left
    refine ⟨hσ, ?_⟩
    rwa [(hm x hx).torsion (by rw [hσ]; norm_num) (la_inv (hf x hx))]
  · right
    refine ⟨(hm x hx).σ.trans σ, ?_⟩
    rwa [HybridGeometry.scalar_eq ((hu.eventually_mem hx).mono (fun x' hx' => hm x' hx'))
      (hf x hx).smoothAt (la_inv (hf x hx)) (hb.g _)]

private theorem hardy_match (ha : a.Regular o) (hb : b.Regular p)
    (hf : ∀ x ∈ u, LocalDiffeomorphismAt ⊤ f x) (hi : InjOn f u)
    (hm : ∀ x ∈ u, a.MatchesAt b f x)
    (hcover : {x | 0 < a.σ x} ⊆ u) {C ε : ℝ}
    (h : SignInequality b.g {y | 0 < b.σ y} (fun y => (b.kahlerData y).axis) C ε) :
    SignInequality a.g {x | 0 < a.σ x} (fun x => (a.kahlerData x).axis) C ε := by
  refine h.pull ha.g hb.g
    (isOpen_lt continuous_const ha.σ.continuous)
    (fun x hx => hf x (hcover hx)) (hi.mono hcover) ?_
    (fun x hx => (hm x (hcover hx)).g.symm) ?_
  · intro x hx
    change 0 < b.σ (f x)
    rw [← (hm x (hcover hx)).σ]
    exact hx
  · intro x hx
    exact (hm x (hcover hx)).axis hx

/-- Transfer flat costs from Y across replacing a dark cap. -/
theorem transplant (ha : a.Regular o) (hb : b.Regular p) (hu : IsOpen u)
    (inside : ∀ x ∈ u, Inside x)
    (hf : ∀ x ∈ u, LocalDiffeomorphismAt ⊤ f x)
    (hi : InjOn f u)
    (hm : ∀ x ∈ u, a.MatchesAt b f x)
    (clean : ∀ x ∉ u, a.σ x = 0 ∧ 0 ≤ a.g.scalar x)
    (dark : ∀ y ∉ f '' u, b.σ y = 0)
    {ν C ε e : ℝ} (hε : 0 ≤ ε) (he : 0 ≤ e) (h : b.VanishingTransitionMarker ν C ε e) :
    a.VanishingTransitionMarker ν C ε e := by
  classical
  rcases h with ⟨d, hd⟩
  have hs := fun x hx => (hf x hx).smoothAt
  have cover : {x | 0 < a.σ x} ⊆ u := by
    intro x hx
    by_contra hn
    exact (show 0 < a.σ x from hx).ne' (clean x hn).1
  have eq : (∫ x, a.energyCutoff x ∂a.g.volumeMeasure) = ∫ y, b.energyCutoff y ∂b.g.volumeMeasure := by
    apply integral_match hu hs hi hm
    · exact fun x hx => HybridGeometry.energyCutoff_zero (by rw [(clean x hx).1]; norm_num)
    · exact fun y hy => HybridGeometry.energyCutoff_zero (by rw [dark y hy]; norm_num)
    · intro x hx
      rw [HybridGeometry.energyCutoff, HybridGeometry.energyCutoff, (hm x hx).σ]
  have cov := cov_of_match hu hs hi hm
  refine ⟨u.indicator (fun x => d (f x)), {
    inside := fun x hx => inside x (cover hx)
    d_nonneg := fun x => indicator_nonneg (fun x _ => hd.d_nonneg (f x)) x
    d_integrable := ?_
    r_mem := fun _ => ⟨le_rfl, zero_le_one⟩
    r_measurable := measurable_const
    clear := ?_
    mass_lo := by rw [eq]; exact hd.mass_lo
    mass_hi := by rw [eq]; exact hd.mass_hi
    errorBound := ?_
    transitionEstimate := TransitionSobolev.zero (div_nonneg he hε)
    signInequality := hardy_match ha hb hf hi hm cover hd.signInequality
  }⟩
  · rw [integrable_indicator_iff hu.measurableSet]
    simpa only [one_smul] using
      (cov.integrableOn_image d).mp (hd.d_integrable.integrableOn)
  · intro x
    by_cases hx : x ∈ u
    · rw [indicator_of_mem hx]
      exact fun h => clear_match hb hu hf hm hx (hd.clear _ h)
    · rw [indicator_of_notMem hx]
      rcases clean x hx with ⟨σ, sc⟩
      intro _
      exact Or.inr ⟨σ, by simp [max_eq_left (neg_nonpos.mpr sc)]⟩
  · rw [integral_indicator hu.measurableSet]
    refine le_trans ?_ hd.errorBound
    have h := setIntegral_le_integral (s := f '' u) hd.d_integrable (.of_forall hd.d_nonneg)
    rwa [cov.integral_image, show (fun x => (1 : ℝ) • d (f x)) = (fun x => d (f x)) by simp] at h

end

/-!
## Transplant flat costs across cap surgery
-/

namespace LocalizedPath

variable {k : LocalizationParameters} {R : ℝ} {s : CountTransfer} (f : LocalizedPath k R s)

private theorem clean_cap (p : Slope) {x} (hx : x ∈ range (s.glue p).right) :
    (f.endpointGeometry p).σ x = 0 ∧ 0 ≤ (f.endpointGeometry p).g.scalar x := by
  rcases hx with ⟨w, rfl⟩
  refine ⟨f.zero_cap p w, ?_⟩
  rw [← HybridGeometry.scalar_eq (Eventually.of_forall (f.right p))
    ((f.compatible.glue p).smooth_right w) (f.compatible.right p w trivial).isInvertible ((f.good p).g _)]
  simpa only [neg_zero] using
    (bound_drumBase p 0 (le_refl 0) w).scalar zero_lt_one

theorem flatE :
    f.exterior.VanishingTransitionMarker (HybridGeometry.torsionTolerance k.A) k.C (f.geometryPath.scale 1) k.η := by
  let g := s.glue .old
  have hg : g.Regular := f.compatible.glue .old
  let u := (g.left ⁻¹' range g.right)ᶜ
  have hu : IsOpen u := (hg.closed_right.preimage hg.smooth_left.continuous).isOpen_compl
  have nseam (x) (hx : x ∈ u) : x ∉ g.leftTube.seam :=
    mt g.left_mem_right.mpr hx
  refine transplant f.capMatching.exteriorData_regular (f.good .old) hu ?_
    (fun x hx => hg.localDiffeomorphismAt_left (nseam x hx)) g.left_inv.injective.injOn
    (fun x _ => f.left .old x) ?_ ?_
    (f.geometryPath.small 1).1.le k.eff.eta_pos.le f.geometryPath.flat
  · intro x hx
    refine (f.compatible.covers x).resolve_right ?_
    rw [← f.compatible.left_collar .old]
    exact nseam x hx
  · intro x hx
    have hx' : g.left x ∈ range g.right := not_not.mp hx
    rw [(f.left .old x).σ,
      HybridGeometry.scalar_eq (Eventually.of_forall (f.left .old)) (hg.smooth_left x)
        (f.compatible.left .old x trivial).isInvertible ((f.good .old).g _)]
    exact f.clean_cap .old hx'
  · intro x hx
    suffices h : x ∈ range g.right from (f.clean_cap .old h).1
    rcases g.cases x with ⟨w, rfl⟩ | h
    · by_contra h
      exact hx ⟨w, h, rfl⟩
    · exact h

theorem flat (p : Slope) :
    (f.endpointGeometry p).VanishingTransitionMarker (HybridGeometry.torsionTolerance k.A) k.C (f.geometryPath.scale 1) k.η := by
  let g := s.glue p
  have hg : g.Regular := f.compatible.glue p
  let u := (range g.right)ᶜ
  have hu : IsOpen u := hg.closed_right.isOpen_compl
  have left {x} (hx : x ∈ u) := (g.cases x).resolve_right hx
  have inv : LeftInvOn g.left g.leftInv u := fun _ hx => g.left_leftInv (left hx)
  have nseam {w} (hx : g.left w ∈ u) : w ∉ g.leftTube.seam := mt g.left_mem_right.mpr hx
  refine transplant (f.good p) f.capMatching.exteriorData_regular hu (fun x _ => Boundaryless.inside x)
    ?_ inv.injOn ?_ ?_ ?_ (f.geometryPath.small 1).1.le k.eff.eta_pos.le f.flatE
  · intro x hx
    rcases left hx with ⟨w, rfl⟩
    exact (hg.localInverseAt_left (nseam hx)).symm.localDiffeomorphismAt
  · intro x hx
    rcases left hx with ⟨w, rfl⟩
    exact (f.left p w).inv (hg.localInverseAt_left (nseam hx))
  · intro x hx
    exact f.clean_cap p (not_not.mp hx)
  · intro x hx
    rw [(f.left p x).σ]
    have hr : g.left x ∈ range g.right := by
      by_contra h
      exact hx ⟨g.left x, h, g.left_inv x⟩
    exact (f.clean_cap p hr).1

end LocalizedPath

/-!
## Capture estimates

Energy, clamp and core-power bounds on the closed spaces (both slopes at surgery).
-/

section

variable {k : LocalizationParameters} {R : ℝ} {s : CountTransfer}

namespace LocalizedPath

variable (f : LocalizedPath k R s)

theorem annulus (p : Slope) :
    Holonomy.ExteriorHolonomy (s.orientation p) (f.endpointGeometry p) R (s.glue p).tube := by
  have h := f.exteriorAnnulus
  rw [← f.compatible.left_collar p] at h
  exact Holonomy.ExteriorHolonomy.of_left (f.compatible.glue p) (f.compatible.left p) (f.left p) h

theorem clean {p : Slope} (x)
    (hx : x ∈ (s.glue p).tube.range ∪ range (s.glue p).right) :
    (f.endpointGeometry p).σ x = 0 := by
  rcases hx with h | ⟨w, rfl⟩
  · exact f.zero_tube _ _ h
  · exact f.zero_cap _ _

variable {p : Slope} {B : Bundle (s.filling p) SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup} {z : Configuration (s.filling p)}

theorem estimateHypotheses (m : s.Mark p B v) (hz : B.SmoothConfig ⊤ z) (hop : (s.equation p).operator B z = 0) :
    Energy.EstimateHypotheses (f.endpointGeometry p) (s.orientation p) (s.equation p) B z k.A k.C (f.t 1) where
  base := f.good p
  bound := f.bound p
  associatedEquation := by rw [m.rot]; exact f.associatedEquation p
  bundle := m.regular_bundle
  config := hz
  op := hop
  edge x hx := (hx (Boundaryless.inside x)).elim

theorem energyBounds (m : s.Mark p B v) (hz : B.SmoothConfig ⊤ z)
    (hop : (s.equation p).operator B z = 0) :
    Energy.EnergyBounds (f.endpointGeometry p) (s.equation p) B z k.L (f.geometryPath.scale 1) :=
  (k.eff.closed (f.small 1) (f.flat p).strong (f.estimateHypotheses m hz hop)
    m.charge.le (Or.inr ⟨f.flat p, f.finalScale⟩)).1

theorem smallEnergy {δ : ℝ}
    (m : s.Mark p B v) (hz : B.SmoothConfig ⊤ z) (hop : (s.equation p).operator B z = 0) (hδ : f.geometryPath.scale 1 ≤ δ) :
    Seam.SmallEnergyOn (s.equation p) B z k.L δ ((s.glue p).tube.range ∪ range (s.glue p).right) :=
  (Seam.smallEnergyOn_of_energyBounds (f.good p) m.regular_bundle (f.estimateHypotheses m hz hop).associatedEquation.good hz
    (f.energyBounds m hz hop) f.clean).mono le_rfl hδ Subset.rfl

variable {Q : Bundle s.exterior SpinGaugeGroup} {u : s.exterior → SpinGaugeGroup}

/-- Guard measurements match exactly between closed and exterior. -/
theorem mass_left (hu : SpinGaugeGroup.rot ∘ u = s.exteriorGauge p) :
    Energy.regularOrbitIntegral f.exterior s.exteriorEquation ((B.pull (s.glue p).left).act Q u
      (Configuration.pull (s.glue p).left z)) =
    Energy.regularOrbitIntegral (f.endpointGeometry p) (s.equation p) z := by
  rw [Energy.regularOrbitIntegral, Energy.regularOrbitIntegral, f.surgeryFamily.synthE.metric, (f.associatedEquation p).metric]
  refine integral_match (f := (s.glue p).left) isOpen_univ
    (fun x _ => (f.compatible.glue p).smooth_left x)
    (s.glue p).left_inv.injective.injOn (fun x _ => f.left p x)
    _ _ (fun _ h => (h trivial).elim) ?_ ?_
  · rw [image_univ]
    intro y hy
    have hr := ((s.glue p).cases y).resolve_left hy
    rw [Energy.regularOrbitDensity, HybridGeometry.energyCutoff_zero, zero_mul]
    rw [f.clean y (Or.inr hr)]
    norm_num
  · intro x _
    refine Energy.regularOrbitDensity_matches (by rw [f.compatible.orientation_filling]; exact f.good p) (f.associatedEquation p).metric
      (((f.compatible.filling_equation p).solder _ trivial).2.self_of_nhdsWithin (mem_insert _ _))
      (f.compatible.left p x trivial).isInvertible (f.left p x)
      (u x) ?_ rfl
    rw [show SpinGaugeGroup.rot (u x) = _ from congrFun hu x, ← f.compatible.equation_on_exterior p]
    rfl

include f in
theorem clamp_neg (m : s.Mark p B v)
    (hz : B.SmoothConfig ⊤ z) (hop : (s.equation p).operator B z = 0)
    (hu : SpinGaugeGroup.rot ∘ u = s.exteriorGauge p) :
    s.clamp Q ((B.pull (s.glue p).left).act Q u
      (Configuration.pull (s.glue p).left z)) < 0 := by
  rw [f.clamp]
  exact sub_neg.mpr (lt_of_le_of_lt
    (le_of_eq_of_le (f.mass_left hu) (f.energyBounds m hz hop).clamp)
    (half_lt_self (f.geometryPath.small 1).1))

theorem depth (hR : 0 ≤ R) : f.geometryPath.scale 1 ≤ Real.exp (-R) :=
  (f.geometryPath.small 1).2.trans (Real.exp_le_exp.mpr (by linarith))

end LocalizedPath

theorem eventually_captureInput (k : LocalizationParameters) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ s : CountTransfer, LocalizedPath k R s →
      s.HolonomyBound ∧ Seam.RestrictionData s k.L δ := by
  obtain ⟨r, hr, h⟩ := Holonomy.eventually_endpointHolonomyBounds k.L hδ
  filter_upwards [h, eventually_depth hr, eventually_depth hδ, eventually_ge_atTop (0 : ℝ)]
    with R h hr hd hR
  intro s f
  have power p B v (m : s.Mark p B v) z (hz : B.SmoothConfig ⊤ z) (hop : (s.equation p).operator B z = 0) :=
    h f.compatible m (f.estimateHypotheses m hz hop) (f.energyBounds m hz hop)
      (f.depth hR) (f.annulus p) (f.smallEnergy m hz hop ((f.geometryPath.small 1).2.trans hr))
  refine ⟨fun p B v m z hz hop => (power p B v m z hz hop).2.2, ?_⟩
  intro p t e B v u fr _ _ m fit z hz hop
  obtain ⟨h₁, h₂, _⟩ := power p B v m z hz hop
  exact ⟨f.smallEnergy m hz hop ((f.geometryPath.small 1).2.trans hd),
    f.clamp_neg m hz hop (congrArg BundleGluing.identifyLeft fit.rot), h₁, h₂⟩

end

/-!
## Localization implies the count transfer hypotheses
-/

section

variable {k : LocalizationParameters} {R : ℝ} {s : CountTransfer}

namespace LocalizedPath

variable (f : LocalizedPath k R s)
include f

theorem opening (H : Closed.ClosedEstimates k.A k.C k.η k.t₀ k.coreModel R) :
    Nonempty (Marking.Opening (s.orientation .old) (s.rotationBundle .old).bundle
      (s.glue .old).right (s.capGauge .old) (s.equation .old)) := by
  rw [← f.surgeryFamily.surgery]
  exact H.opening
    (f.compatible.oriented .old) (f.compatible.rotationBundle .old).regular_bundle
    (s.glue .old).right_inj (f.compatible.glue .old).smooth_right (f.compatible.rotation_gluing .old).regular_right_map
    f.geometryPath.good f.surgeryFamily.fam f.geometryPath.bound f.surgeryFamily.associatedEquation
    f.geometryPath.continuous_scale f.geometryPath.small f.small f.finalScale
    f.geometryPath.strong f.geometryPath.exact_zero f.geometryPath.flat
    f.surgeryFamily.cap f.geometryPath.initialCore f.initialScale f.geometryPath.coreHolonomy

theorem closing (H : Closed.ClosedEstimates k.A k.C k.η k.t₀ k.coreModel R) :
    Closed.EndpointConditions (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new) :=
  H.closing (f.compatible.oriented .new) (f.compatible.rotationBundle .new).regular_bundle
    (f.good .new) (f.bound .new) (f.associatedEquation .new)
    (f.geometryPath.small 1) (f.small 1) f.finalScale (f.flat .new)

theorem surgery :
    Seam.Surgery s f.exterior k.A k.C (f.geometryPath.scale 1) k.η (f.t 1) where
  compatible := f.compatible
  good := f.capMatching.exteriorData_regular
  bound := f.exteriorBound
  strong := f.flatE.strong
  associatedEquation := f.surgeryFamily.synthE
  clean := f.zeroE
  clamp := f.clamp

end LocalizedPath

/-- For any sufficiently tight guard radii, all sufficiently deep stages are ready
for the count transfer. -/
theorem eventually_transfer_hypotheses (k : LocalizationParameters) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ε > 0, ∀ᶠ R in atTop,
    ∀ s : CountTransfer, LocalizedPath k R s → s.Hypotheses ρ ε := by
  filter_upwards [Seam.production k.eff, self_mem_nhdsWithin] with ρ he hρ
  obtain ⟨δ, hδ, hc⟩ := Seam.produce_capture k.L hρ
  intro ε hε
  filter_upwards [
    Closed.effective k.eff k.t₀ k.regularCoreModel,
    eventually_captureInput k hδ,
    he ε hε, eventually_ge_atTop (0 : ℝ)
  ] with R H hi he hR
  intro s f
  have ext := he s _ _ _ _ (f.small 1) (f.depth hR) f.surgery f.exteriorAnnulus
  exact {
    compatible := f.compatible
    opening := f.opening H
    endpoint := f.closing H
    holonomy := (hi s f).1
    exterior := ext
    restriction := hc s f.compatible (hi s f).2 ext.clamp
  }

/-- The geometric hypotheses on the filling suffice to transfer the monopole count. -/
public theorem count_transfer_hypotheses {X : MeasuredManifold.{0} (Rn 4)}
    (h : GeometricInput X) : CountTransfer.AdmitsTransfer X := by
  obtain ⟨k, hk⟩ := eventually_exists_localizedPath h
  filter_upwards [eventually_transfer_hypotheses k] with ρ hr
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨R, h, s, eq, ⟨f⟩⟩ := ((hr ε he).and hk).exists
  exact ⟨s, h s f, eq⟩

end

end Yamabe.Localization

end

end OAI
