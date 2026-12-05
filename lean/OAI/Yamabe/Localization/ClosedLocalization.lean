module

public import OAI.Yamabe.Localization.ClosedEstimates
import OAI.Yamabe.Uhlenbeck.Compactness
import OAI.Yamabe.Localization.OrbitDistance
import OAI.Yamabe.Localization.GeometricInequalitiesBasic
import OAI.Yamabe.Localization.InitialSolution
import OAI.Yamabe.Localization.CoreHolonomy
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.Localization.UniformBounds
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.GaugeStabilizer
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.Manifolds.ParameterDomains

namespace OAI

/-!
# Closed manifolds: from localization energy to guarded and released islands.

We work at the smooth level. In particular nothing in this file appeals
to a degree transport lemma. We need *all* the guarded solutions to form
an island, not just compactness of the family over one gauge class.
A posteriori guard is simultaneously open and closed among solutions.
-/

set_option maxSynthPendingDepth 8
set_option autoImplicit false
noncomputable section

namespace Yamabe.Localization.Closed

open Manifolds Monopole TorusCap Clutching Fredholm
open Filter Set Topology MeasureTheory
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]

/-! ## Guarded island lemma -/

private theorem select_eventually {α β : Type} [Nonempty β] {l : Filter α}
    {P : α → β → Prop} (h : ∀ᶠ i in l, ∃ b, P i b) : ∃ f : α → β, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

omit [ConnectedSpace X] in
/-- Uhlenbeck compactness for a sequence on the path. -/
private theorem compact_mod_gauge {B : Bundle X SpinGaugeGroup} {q : ℝ → Equation X}
    (hB : B.Regular ⊤) (hq : Equation.RegularFamily B.rotationBundle q)
    {L M : ℝ} (hsmall : M < Uhlenbeck.Compactness.threshold)
    {U : Ultrafilter ℕ} {s : ℕ → ℝ} {s' : ℝ} {z : ℕ → Configuration X}
    (hs : Tendsto s U (𝓝 s'))
    (h : ∀ᶠ n in U.toFilter, SolutionSet (q (s n)) B (z n) ∧ (∀ x, ‖(z n).v x‖ ≤ L) ∧
      (∫ x, ‖(q (s n)).Fminus B (z n).A x‖ ^ 2 ∂(q (s n)).metric.volumeMeasure) ≤ M) :
    ∃ (z' : Configuration X) (g : ℕ → X → SpinGaugeGroup), SolutionSet (q s') B z' ∧
      (∀ᶠ n in U.toFilter, B.Gauge B ⊤ (g n)) ∧
      B.ConfigConverges U ⊤ (fun n => B.act B (g n) (z n)) z' := by
  -- Encode parameter convergence in a single smooth family.
  let sbar : FilterLimit U.toFilter → ℝ := FilterLimit.extend s s'
  have hsbar : Smooth ⊤ sbar := smooth_from_param (FilterLimit.continuous_extend.mpr hs)
  let Q := Equation.pack (q ∘ sbar)
  have hQ : Q.RegularBackground (B.rotationBundle.pull Prod.snd) :=
    (Equation.regularBackground_pack_iff hB.rotationBundle).mpr (hq.comp hsbar hB.rotationBundle)
  obtain ⟨Z, hZ, hz', hg⟩ :=
    Uhlenbeck.Compactness.compact_fixed (U := U) (z := z) (C := L) hB hQ hsmall (by
      filter_upwards [h] with n hn
      have eqn : Q.slice (.at n) = q (s n) := rfl
      rw [eqn, Uhlenbeck.Compactness.energy, Measure.restrict_univ]
      exact ⟨hn.1.1, hn.1.2, hn.2⟩)
  obtain ⟨g, hg⟩ := select_eventually hg
  have hw : B.ConfigConverges U ⊤ (fun n => Z ∘ Prod.mk (.at n)) (Z ∘ Prod.mk .limitPoint) := by
    apply Bundle.ConfigConvergesOn.of_smoothConfigAt isOpen_univ
    have e : FilterLimit.extend₂ (fun n => Z ∘ Prod.mk (.at n)) (Z ∘ Prod.mk .limitPoint) = Z := by
      funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
    rw [e]
    exact fun _ _ => hZ.smoothConfigAt
  have eqn : Q.slice .limitPoint = q s' := rfl
  rw [eqn] at hz'
  refine ⟨_, g, ⟨hw.limit hB, hz'⟩, hg.mono fun _ hn => ⟨hn.1, hn.2.1⟩, hw.congr ?_ (fun _ _ => rfl)⟩
  filter_upwards [hg] with n hn
  exact fun x _ => congrFun hn.2.2.symm x

/-- A clamp function can pick out an island provided:
* it's invariant and continuous under smooth convergence,
* the prospective island is free and misses the level set,
* clamp implies uniform pointwise spinor bound and small ASD curvature energy. -/
private theorem isolatedLocusOn_of_clamped {B : Bundle X SpinGaugeGroup} {q : ℝ → Equation X}
    (hB : B.Regular ⊤) (hq : Equation.RegularFamily B.rotationBundle q)
    (f : ℝ → Configuration X → ℝ)
    (hcont : ∀ (U : Ultrafilter ℕ) (s : ℕ → ℝ) (s' : ℝ) (z : ℕ → Configuration X) (z' : Configuration X),
      Tendsto s U (𝓝 s') → B.ConfigConverges U ⊤ z z' →
      Tendsto (fun n ↦ f (s n) (z n)) U (𝓝 (f s' z')))
    (hinv : ∀ s z g, SolutionSet (q s) B z → f s z ≤ 0 → B.Gauge B ⊤ g → f s (B.act B g z) ≤ 0)
    {L M : ℝ} (hsmall : M < Uhlenbeck.Compactness.threshold)
    (hb : ∀ s z, SolutionSet (q s) B z → f s z ≤ 0 →
      f s z < 0 ∧ Energy.FreePoint z ∧ (∀ x, ‖z.v x‖ ≤ L) ∧
        (∫ x, ‖(q s).Fminus B z.A x‖ ^ 2 ∂(q s).metric.volumeMeasure) ≤ M) :
    IsolatedFamily q univ B univ (fun s z ↦ f s z ≤ 0) where
  invariant := by
    intro s _ z g hz h gz _ _
    exact hinv s z g hz h gz
  free := by
    intro s z g _ hz h gz _ e
    exact Bundle.gauge_eq_one_of_act_of_free hB (hz.1.of_le le_top)
      (gz.of_le le_top) e (hb s z hz h).2.1
  compact U s s' z _ hs he := by
    obtain ⟨z', g, hz', hg, hconv⟩ :=
      compact_mod_gauge (U := U) (z := z) (L := L) hB hq hsmall hs
        (he.mono fun _ hn => ⟨hn.2.1, (hb _ _ hn.2.1 hn.2.2).2.2⟩)
    refine ⟨z', g, hz', ?_, ?_, hconv⟩
    · apply le_of_tendsto (hcont U s s' _ _ hs hconv)
      filter_upwards [he, hg] with n hn gn
      exact hinv _ _ _ hn.2.1 hn.2.2 gn
    · filter_upwards [hg] with n gn
      exact ⟨gn, mem_univ _⟩
  isolated U s s' z z' _ hs _ hz' h hconv := by
    exact ((hcont U s s' z z' hs hconv).eventually
      (gt_mem_nhds (hb s' z' hz' h).1)).mono fun _ h' ↦ h'.le

/-! ## Bookkeeping -/

/-- Input at one point of a closed equation path. -/
private structure SmallEnergyHypotheses (A C L η R : ℝ) (o : Orientation X) (P : Bundle X SO4)
    (b : HybridGeometry X) (q : Equation X) (ε t e : ℝ) : Prop where
  eff : Energy.EstimateConstants A C L η
  uh : Real.exp (-1.01 * R) < Uhlenbeck.Compactness.threshold
  orien : o.Regular
  p : P.Regular ⊤
  base : b.Regular o
  bound : b.Bound A C
  associatedEquation : b.AssociatedEquation o P q A t
  tiny : ε ∈ Ioc 0 (Real.exp (-1.01 * R))
  small : Energy.Small η ε e t
  strong : b.GeometricEstimates (HybridGeometry.torsionTolerance A) C ε e

namespace SmallEnergyHypotheses

variable {A C L η R : ℝ} {o : Orientation X} {P : Bundle X SO4} {b : HybridGeometry X}
  {q : Equation X} {ε t e : ℝ} (S : SmallEnergyHypotheses A C L η R o P b q ε t e)

include S

open Energy (regularOrbitIntegral)
variable {B : Bundle X SpinGaugeGroup} {z : Configuration X}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] [ConnectedSpace X] in
private theorem estimateHypotheses (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hz : SolutionSet q B z) :
    Energy.EstimateHypotheses b o q B z A C t :=
  { base := S.base
    bound := S.bound
    associatedEquation := by rw [hr]; exact S.associatedEquation
    bundle := hB
    config := hz.1
    op := hz.2
    edge := fun x hx => (hx (Boundaryless.inside x)).elim }

omit [LocallyCompactSpace X] [ConnectedSpace X] in
/-- At the exactly calibrated geometry, the guarded solutions are precisely
the parallel regular ones; no additional guard estimate on canonical data
is needed to apply the seed theorem. -/
private theorem guard_iff_exact (hx : b.FullyCalibrated (HybridGeometry.torsionTolerance A) C ε e)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (ht : charge o B.adjointGaugeBundle = target)
    (hz : SolutionSet q B z) :
    regularOrbitIntegral b q z - ε ≤ 0 ↔
      q.nabla B z.A z.v = 0 ∧ ∀ x, (b.kahlerData x).distRegularOrbit (q.solderForm x) (z.v x) = 0 := by
  rw [sub_nonpos]
  constructor
  · intro h
    exact (S.eff.closed S.small S.strong (S.estimateHypotheses hB hr hz) ht.le (.inl h)).2.2.2 hx
  · rintro ⟨_, hv⟩
    exact (Energy.regularOrbitIntegral_eq_zero hv).trans_le S.tiny.1.le

omit [LocallyCompactSpace X] [ConnectedSpace X] in
private theorem release (hf : b.VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C ε e)
    (hf' : Real.exp (-t) ≤ η * ε)
    (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (ht : charge o B.adjointGaugeBundle = target)
    (hz : SolutionSet q B z) :
    regularOrbitIntegral b q z - ε ≤ 0 := by
  rw [sub_nonpos]
  obtain ⟨he, _⟩ := S.eff.closed S.small S.strong (S.estimateHypotheses hB hr hz) ht.le (.inr ⟨hf, hf'⟩)
  exact he.clamp.trans (half_lt_self S.tiny.1).le

/-- For released equations we can apply the clamp argument with a
constant negative clamp function. This yields compactness of the
_unrestricted_ target-charge solution space on each combined bundle.
The energy estimate also excludes lower charges (on the grid). -/
private theorem closing (hf : b.VanishingTransitionMarker (HybridGeometry.torsionTolerance A) C ε e)
    (hf' : Real.exp (-t) ≤ η * ε) :
    EndpointConditions o P q where
  isolatedLocus B hB hr ht := by
    have hq : Equation.RegularFamily B.rotationBundle (fun _ : ℝ ↦ q) := by
      rw [hr]
      exact S.associatedEquation.good.regularFamily_aux S.p
    have hi := isolatedLocusOn_of_clamped (L := L) hB hq (fun _ _ ↦ -1)
      (fun _ _ _ _ _ _ _ => tendsto_const_nhds)
      (fun _ _ _ _ h _ => h) S.uh (by
        intro _ z hz _
        obtain ⟨he, hfree, _⟩ := S.eff.closed S.small S.strong (S.estimateHypotheses hB hr hz) ht.le (.inr ⟨hf, hf'⟩)
        exact ⟨neg_one_lt_zero, hfree, he.spin, he.asd.trans S.tiny.2⟩)
    rw [← eq_true (show (-1 : ℝ) ≤ 0 from neg_one_lt_zero.le)]
    exact hi.isolatedLocus (mem_univ (0 : ℝ))
  lower B hB hr hg ht z hz h := by
    have he := S.eff.closed S.small S.strong (S.estimateHypotheses hB hr ⟨hz, h⟩) ht.le (.inr ⟨hf, hf'⟩)
    exact ht.ne (he.2.2.1 hg)
  coercive := by
    have hA := S.eff.A_one
    refine ⟨HybridGeometry.controlConstant A C, HybridGeometry.one_le_controlConstant .., fun x => ?_⟩
    exact (S.associatedEquation.control S.p S.base S.bound hA (hA.trans S.eff.A_le) x).quartic

end SmallEnergyHypotheses

/-! ## Clamped path -/

open Energy (regularOrbitIntegral)
variable {A C L η R : ℝ} {o : Orientation X} {P : Bundle X SO4} {b : ℝ → HybridGeometry X}
  {q : ℝ → Equation X} {ε t : ℝ → ℝ} {e : ℝ}

private theorem path_isolatedLocusOn
    (S : ∀ s, SmallEnergyHypotheses A C L η R o P (b s) (q s) (ε s) (t s) e)
    (hb : HybridGeometry.RegularFamily o b) (hq : Equation.RegularFamily P q) (hc : Continuous ε)
    {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (ht : charge o B.adjointGaugeBundle = target) :
    IsolatedFamily q univ B univ (fun s z ↦ regularOrbitIntegral (b s) (q s) z - ε s ≤ 0) := by
  subst P
  refine isolatedLocusOn_of_clamped (L := L) hB hq
    (fun s z => regularOrbitIntegral (b s) (q s) z - ε s) ?_ ?_ (S 0).uh ?_
  · intro U s s' z z' hs hz
    let sbar : FilterLimit U.toFilter → ℝ := FilterLimit.extend s s'
    let zbar : FilterLimit U.toFilter → Configuration X := FilterLimit.extend z z'
    have cont : ContinuousAt (fun i ↦ regularOrbitIntegral (b (sbar i)) (q (sbar i)) (zbar i)) .limitPoint := by
      apply Energy.continuousAt_regularOrbitIntegral hb hq (fun s ↦ (S s).associatedEquation.orient) (fun s ↦ (S s).associatedEquation.metric)
        hB (FilterLimit.continuous_extend.mpr hs)
      intro x
      exact ((hz.of_le (show 0 ≤ _ from le_top)).smoothConfigAt isOpen_univ (mem_univ x)).v
    exact (FilterLimit.continuousAt_limitPoint.mp cont).sub ((hc.tendsto s').comp hs)
  · intro s z g hz hw hg
    rw [Energy.regularOrbitIntegral_act _ _ _ hg.rotationBundle]
    exact hw
  · intro s z hz hw
    obtain ⟨he, hfree, _⟩ := (S s).eff.closed (S s).small (S s).strong ((S s).estimateHypotheses hB rfl hz)
      ht.le (.inl (sub_nonpos.mp hw))
    exact ⟨sub_neg.mpr (he.clamp.trans_lt (half_lt_self (S s).tiny.1)), hfree, he.spin,
      he.asd.trans (S s).tiny.2⟩

/-! ## Putting it together -/

public theorem effective_aux : HasClosedEstimates := by
  intro A C L η heff t₀ coreModel hCoreModel
  -- Large depth takes care of both the Uhlenbeck threshold and
  -- pocket-window detection.
  have hu : ∀ᶠ R in atTop, Real.exp (-1.01 * R) < Uhlenbeck.Compactness.threshold :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show (-1.01 : ℝ) < 0 by norm_num))).eventually
      (gt_mem_nhds Uhlenbeck.Compactness.threshold_pos)
  filter_upwards [hu, eventually_ge_atTop (0 : ℝ),
    Holonomy.eventually_coreHolonomyBounds hCoreModel heff.A_one t₀ L] with R huh hR hhol
  constructor
  · intro X _ _ _ o P j r b q capFrame ε t e ho hP hj_inj hj hr hb hq hbnd hsy hε htiny hsmall
      hf' hstrong hx hf hfr hbirth ht hpocket
    have S (s) : SmallEnergyHypotheses A C L η R o P (b s) (q s) (ε s) (t s) e :=
      ⟨heff, huh, ho, hP, hb.good s, hbnd s, hsy s, htiny s, hsmall s, hstrong s⟩
    refine ⟨{
      path := q
      guard := fun s _ z ↦ regularOrbitIntegral (b s) (q s) z - ε s ≤ 0
      smooth := hq
      positive := fun s ↦ (hsy s).orient
      surgery := rfl
      release := fun _ hB hrot hcharge _ hz ez =>
        (S 1).release hf hf' hB hrot hcharge ⟨hz, ez⟩
      guard_iso := ?_
      isolatedLocusOn := fun _ ↦ path_isolatedLocusOn S hb hq hε
      isolatedLocus := ((S 1).closing hf hf').isolatedLocus
      seed := ?_
      window := ?_ }⟩
    · intro s B C hB hBr hC hCr g hg z hz hw
      rw [Energy.regularOrbitIntegral_act _ _ _ hg.rotationBundle]
      exact hw
    · refine InitialSolution.exists_canonical_solution ho hP (S 0).base heff.A_one heff.A_le (hbnd 0) hx.σ hx.vol (hsy 0)
        hj hr (hfr 0) hbirth ?_
      intro B hB hrot hcharge z hz ez
      exact (S 0).guard_iff_exact hx hB hrot hcharge ⟨hz, ez⟩
    · intro B hB hrot hcharge v hv s _ z hz hw
      have hready := (S s).estimateHypotheses hB hrot hz
      have he := (heff.closed (hsmall s) (hstrong s) hready hcharge.le (.inl (sub_nonpos.mp hw))).1
      have hε' : ε s ≤ Real.exp (-R) := (htiny s).2.trans (Real.exp_le_exp.mpr (by linarith only [hR]))
      refine hhol (X := X) hj hj_inj hv hready he hε' (ht s) ?_
      rw [hfr]
      exact hpocket s
  · intro X _ _ _ o P b q ε t e ho hP hb hbnd hsy htiny hsmall hf' hf
    have S : SmallEnergyHypotheses A C L η R o P b q ε t e :=
      ⟨heff, huh, ho, hP, hb, hbnd, hsy, htiny, hsmall, hf.strong⟩
    exact S.closing hf hf'

end Yamabe.Localization.Closed

end
end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.Localization.Closed

/-- Energy clamping yields the required closed-manifold islands. -/
public theorem effective : HasClosedEstimates :=
  effective_aux

end Yamabe.Localization.Closed

end OAI
