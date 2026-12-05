module

public import OAI.Yamabe.Continuation.CompactnessHypotheses
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
import OAI.Yamabe.Continuation.EnergyAccounting
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Uhlenbeck.AugmentedBound
import OAI.Yamabe.Uhlenbeck.Compactness
import OAI.Yamabe.Uhlenbeck.GaugeStabilization
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.Riemannian.Convergence

namespace OAI

/-!
# Charge drop in smooth Uhlenbeck compactness
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.PerturbedEquations.Compactness.Uhlenbeck
open Manifolds Monopole Clutching _root_.OAI.Yamabe.Uhlenbeck

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
variable {I W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Energy profile: square norms of the curvature densities, split by node
and by self-dual/anti-self-dual part. -/
private def profile (o : Orientation X) (q : AugmentedEquation X W)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X) :
    EnergyProfile X Node where
  vol := q.metric.volumeMeasure
  plus n x := ‖DualityComponents.node n (q.Fplus B z.A x)‖ ^ 2
  minus n x := ‖DualityComponents.node n (q.Fminus B z.A x)‖ ^ 2
  k := charge o B.adjointGaugeBundle

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [CompactSpace X] [Boundaryless X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] in
private theorem energy_profile (o : Orientation X) (q : AugmentedEquation X W)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (K : Set X) :
    (profile o q B z).energy K = Compactness.energy q.toEquation B z K := by
  simp only [EnergyProfile.energy, profile, DualityComponents.sum_norm_node_sq, Compactness.energy]

variable {P : Bundle X SO4} {o : Orientation X} {Canonical : Bundle X SpinGaugeGroup → Prop}
  {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)}

private theorem profile_good (h : ChargeHypotheses P o Canonical)
    {q : AugmentedEquation X W} (hq : q.RegularBackgroundOn P ρ univ) (ho : q.solderForm.orient = o)
    {B : Bundle X SpinGaugeGroup} {z : Configuration X} {y : X → W} (hrot : B.rotationBundle = P)
    (hs : q.Solves B ρ z y univ) :
    (profile o q B z).Quantized (8 * Real.pi ^ 2) := by
  have hB : B.Regular ⊤ := fun x => hs.b x trivial
  have ha : B.adjointGaugeBundle.Regular ⊤ := hB.push SpinGaugeGroup.adj
  have hθ : P.SmoothSolder ⊤ q.solderForm := fun x => hq.equation.solder x trivial
  have hconn (n : ℕ∞) : B.adjointGaugeBundle.SmoothConnection n z.A :=
    fun x => SmoothWithin.of_le (hs.conf x trivial).A le_top
  exact
    { finite := by
        have := (Solder.Regular.metric hθ).isLocallyFiniteMeasure
        exact inferInstanceAs (IsFiniteMeasure q.solderForm.metric.volumeMeasure)
      plus_int := integrable_norm_node_sd_curv_sq h.regular_bundle hθ ha (hconn 1)
      minus_int := integrable_norm_node_asd_curv_sq h.regular_bundle hθ ha (hconn 1)
      nonneg := fun _ _ => sq_nonneg _
      quantization := fun n => by
        rw [← ho, ← neg_mul]
        exact mul_charge_energy h.regular_bundle hθ ha (hconn 2) n
      integral_charge := (h.charge_mem_lattice B hB hrot).2 }

variable {T : Type} [TopologicalSpace T]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Boundaryless X] [FiniteDimensional ℝ W] in
private theorem rsm {q : AugmentedEquation (Param T × X) W}
    {P : Bundle (Param T × X) SO4} (hq : q.RegularBackgroundOn P ρ univ) : q.metric.SmoothMetric ⊤ :=
  Solder.Regular.metric (P := P) (fun x => hq.equation.solder x trivial)

omit [Boundaryless X] [FiniteDimensional ℝ W] in
private theorem continuous_volume {q : AugmentedEquation (Param T × X) W}
    {P : Bundle (Param T × X) SO4} (hq : q.RegularBackgroundOn P ρ univ) :
    Continuous (fun p => (q.slice p).metric.volumeMeasure.real univ) := by
  have h := Riemannian.continuous_setIntegral (rsm hq) (f := fun _ => (1 : ℝ))
    continuousOn_const isCompact_univ
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

omit [CompactSpace X] [Boundaryless X] [FiniteDimensional ℝ W] in
/-- Continuity of shifted-difference mass on regular compact sets. -/
private theorem continuous_den {q : AugmentedEquation (Param T × X) W}
    {P : Bundle (Param T × X) SO4} (hP : P.Regular ⊤) (hq : q.RegularBackgroundOn P ρ univ)
    {K : Set X} (hK : IsCompact K)
    {B : Bundle (Param T × X) SpinGaugeGroup} {z : Configuration (Param T × X)}
    (hgood : ∀ a : Param T × X, a.2 ∈ K → B.RegularAt ⊤ a ∧ B.SmoothConfigAt ⊤ z a)
    (o : Orientation X) (C : ℝ) (n : Node) :
    Continuous (fun p =>
      let w := profile o (q.slice p) (B.pull (Prod.mk p)) (z ∘ Prod.mk p)
      ∫ x in K, w.density C n x ∂w.vol) := by
  let f (a : Param T × X) := C -
    (‖DualityComponents.node n (q.Fplus B z.A a)‖ ^ 2 - ‖DualityComponents.node n (q.Fminus B z.A a)‖ ^ 2)
  have hf : ContinuousOn f (univ ×ˢ K) := by
    intro a ha
    obtain ⟨hB, hz⟩ := hgood a ha.2
    have hθ := hq.equation.solder a trivial
    have ha : B.adjointGaugeBundle.RegularAt ⊤ a := hB.push SpinGaugeGroup.adj
    have h₁ := smoothWithin_norm_node_sd_curvW_sq (mem_univ a) uniqueDiffOnLeaves_univ (hP a) hθ ha hz.A n
    have h₂ := smoothWithin_norm_node_asd_curvW_sq (mem_univ a) uniqueDiffOnLeaves_univ (hP a) hθ ha hz.A n
    exact continuousWithinAt_const.sub
      ((h₁.continuousWithinAt.sub h₂.continuousWithinAt).mono (subset_univ _))
  refine (Riemannian.continuous_setIntegral (rsm hq) hf hK).congr ?_
  intro p
  have hs : (fun x => f (p,x)) =
      (profile o (q.slice p) (B.pull (Prod.mk p)) (z ∘ Prod.mk p)).density C n := by
    funext x
    dsimp only [f, Equation.Fplus, Equation.FplusWithin, Equation.Fminus, Equation.FminusWithin, Solder.sd, Solder.asd]
    rw [B.adjointGaugeBundle.curvatureWithin_slice]
    rfl
  exact congrArg (fun g => ∫ x in K, g x ∂(q.slice p).metric.volumeMeasure) hs

variable {l : Filter I}

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel
    X ⊤] [Boundaryless X] in
/-- Eventually uniform bound on the self-dual densities. -/
private theorem plus_bound {q : AugmentedEquation (FilterLimit l × X) W}
    {P : Bundle (FilterLimit l × X) SO4} (hq : q.RegularBackgroundOn P ρ univ)
    {B : I → Bundle X SpinGaugeGroup} {z : I → Configuration X} {y : I → X → W}
    (hs : ∀ i, (q.slice (FilterLimit.at i)).Solves (B i) ρ (z i) (y i) univ)
    {C : ℝ} (hb : ∀ i x, ‖(z i).v x‖ ≤ C ∧ ‖y i x‖ ≤ C) (o : Orientation X) :
    ∃ M, ∀ᶠ i in l, ∀ n x, (profile o (q.slice (FilterLimit.at i)) (B i) (z i)).plus n x ≤ M := by
  obtain ⟨M, hM⟩ := hq.exists_Fplus_bound
    (K := {FilterLimit.limitPoint} ×ˢ univ) (isCompact_singleton.prod isCompact_univ) (subset_univ _) C
  simp only [nhdsWithin_univ] at hM
  refine ⟨M ^ 2, ?_⟩
  have hh := FilterLimit.eventually_forall_of_isCompact isCompact_univ
    (fun x hx => hM (FilterLimit.limitPoint,x) ⟨rfl, hx⟩)
  filter_upwards [hh] with i hi n x
  have hf := hi x trivial _ _ _ ((hs i).zero x trivial) (hb i x).1 (hb i x).2
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) hf 2)
  rw [← DualityComponents.sum_norm_node_sq]
  exact Finset.single_le_sum
    (f := fun n => (profile o (q.slice (FilterLimit.at i)) (B i) (z i)).plus n x)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ n)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Passing to a preferred limiting bundle gives convergence in gauges
on compacta. -/
private theorem convOff
    {B : Bundle (FilterLimit l × X) SpinGaugeGroup} {z : Configuration (FilterLimit l × X)}
    (hrot : B.rotationBundle = P.pull Prod.snd)
    {D : Set X}
    (hgood : ∀ x ∈ Dᶜ, B.RegularAt ⊤ (.limitPoint, x) ∧ B.SmoothConfigAt ⊤ z (.limitPoint, x))
    {B₀ : Bundle X SpinGaugeGroup} (hB₀ : B₀.Regular ⊤)
    {u : X → SpinGaugeGroup} (hu : (B.pull (Prod.mk .limitPoint)).Gauge B₀ ⊤ u) :
    GaugeConvergenceOff l (fun i => B.pull (Prod.mk (.at i))) (fun i => z ∘ Prod.mk (.at i))
      B₀ ((B.pull (Prod.mk .limitPoint)).act B₀ u (z ∘ Prod.mk .limitPoint)) D := by
  intro K hK hKD
  obtain ⟨V, U, hV, hm, hU, hKU, v, hv₀, hvr, hv, hz⟩ :=
    Compactness.stable_configuration (B := B) (z := z) (B₁ := B₀) (u := u) hK
      (fun x hx => (hgood x (hKD hx)).1) hrot
      (fun x hx => (hgood x (hKD hx)).2)
      (fun x _ => hB₀ x) (fun x _ => hu.1 x) hu.2
  refine ⟨U, V, _, hKU, hU, hm, hV, ?_, hz, ?_⟩
  · rw [← hv₀]
    intro x _
    rfl
  · filter_upwards [FilterLimit.tendsto_at (hV.mem_nhds hm)] with i hi
    exact ⟨v (.at i), hv _ hi, hvr _, fun x _ => rfl⟩

private theorem charge_iso (ho : o.Regular)
    {B B' : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hB' : B'.Regular ⊤)
    {u : X → SpinGaugeGroup} (hu : B.Gauge B' ⊤ u) :
    charge o B.adjointGaugeBundle = charge o B'.adjointGaugeBundle :=
  charge_eq_of_smoothBundleMap Rn.finrank ho (hB.push SpinGaugeGroup.adj) (hB'.push SpinGaugeGroup.adj)
    ((hu.1.push SpinGaugeGroup.adj).of_le le_top)

open scoped LieCharts in
omit [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized
    X] [CompactSpace X] [Boundaryless X] in
private theorem goodAt {q : AugmentedEquation (FilterLimit l × X) W}
    {B : Bundle (FilterLimit l × X) SpinGaugeGroup}
    {z : Configuration (FilterLimit l × X)} {y : FilterLimit l × X → W}
    {D : Set X} (hD : D.Finite)
    (hs : q.Solves B ρ z y (univ \ ({.limitPoint} ×ˢ D)))
    (a : FilterLimit l × X) (ha : a.2 ∈ Dᶜ) :
    B.RegularAt ⊤ a ∧ B.SmoothConfigAt ⊤ z a := by
  have h : univ \ ({.limitPoint} ×ˢ D) ∈ 𝓝 a := by
    filter_upwards [continuous_snd.continuousAt (hD.isClosed.isOpen_compl.mem_nhds ha)]
      with p hp using ⟨trivial, fun h' => hp h'.2⟩
  obtain ⟨hA, hv⟩ := hs.conf a (mem_of_mem_nhds h)
  refine ⟨hs.b.regularAt h, ?_, hv.smoothSectionAt h⟩
  -- Connection regularity is local (the potential germ uses leafwise
  -- derivatives only). Spell this out to keep imports small.
  refine Bundle.SmoothSectionAt.congr_of_eventuallyEq (Bundle.SmoothSectionWithin.smoothSectionAt hA h) ?_
  filter_upwards [eventually_eventually_nhds.mpr h] with b hb
  unfold Bundle.potentialWithin Bundle.gaugeWithin Lie.logDerivativeWithin
  change univ \ ({.limitPoint} ×ˢ D) ∈ 𝓝 b at hb
  rw [diffWithin_of_mem _ hb]

private theorem nonpos (n : Node) : target n ≤ 0 := by cases n <;> simp

public theorem solution_compact {l : Ultrafilter I}
    {P : Bundle X SO4} {o : Orientation X} {Canonical : Bundle X SpinGaugeGroup → Prop}
    (h : ChargeHypotheses P o Canonical)
    {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)} (hρ : ∀ k v, ‖ρ k v‖ = ‖v‖)
    {q : AugmentedEquation (FilterLimit l × X) W}
    (hq : q.RegularBackgroundOn (P.pull Prod.snd) ρ univ)
    (hor : ∀ p, (q.slice p).solderForm.orient = o)
    {B : I → Bundle X SpinGaugeGroup}
    (hrot : ∀ i, (B i).rotationBundle = P)
    (hk : ∀ i, charge o (B i).adjointGaugeBundle ≤ target)
    {z : I → Configuration X} {y : I → X → W}
    (hs : ∀ i, (q.slice (FilterLimit.at i)).Solves (B i) ρ (z i) (y i) univ)
    {C : ℝ} (hb : ∀ i x, ‖(z i).v x‖ ≤ C ∧ ‖y i x‖ ≤ C) :
    ∃ (B₀ : Bundle X SpinGaugeGroup) (z₀ : Configuration X) (y₀ : X → W),
      Canonical B₀ ∧ B₀.rotationBundle = P ∧ charge o B₀.adjointGaugeBundle ≤ target ∧
      (q.slice FilterLimit.limitPoint).Solves B₀ ρ z₀ y₀ univ ∧
      ChargeDrop l o B z B₀ z₀ := by
  have hP : (P.pull (Prod.snd : FilterLimit (l : Filter I) × X → X)).Regular ⊤ := h.regular_bundle.pull smooth_snd
  have hq' (p) : (q.slice p).RegularBackgroundOn P ρ univ :=
    hq.slice isOpen_univ hP.regularOn p
  let ps i := profile o (q.slice (FilterLimit.at i)) (B i) (z i)
  have hA : 0 < 8 * Real.pi ^ 2 := by positivity
  have hp : ∀ᶠ i in (l : Filter I), (ps i).Quantized (8 * Real.pi ^ 2) :=
    .of_forall fun i => profile_good h (hq' _) (hor _) (hrot i) (hs i)
  have hv := FilterLimit.continuous_iff.mp (continuous_volume hq)
  obtain ⟨M, hM⟩ := plus_bound hq hs hb o

  -- Uniform energy bound and Uhlenbeck compactness
  obtain ⟨L, hL⟩ := EnergyProfile.energy_bdd hA hp hM
    (.of_forall fun i n => (hk i n).trans (nonpos n)) hv
  have hL' (K) : ∀ᶠ i in (l : Filter I),
      Compactness.energy (q.slice (FilterLimit.at i)).toEquation (B i) (z i) K ≤ L :=
    hL.mono fun i hi => le_of_eq_of_le (energy_profile o _ _ _ K).symm (hi K)
  obtain ⟨D, B', z', y', hD, _, hr', hfin, hs', hs₀, hconc⟩ :=
    Compactness.compact_aug (U := l) (s := univ) (B := B) (z := z) (y := y) (C := C) (M := L)
      hρ isOpen_univ (fun x _ => Boundaryless.inside x) hP.regularOn hq hrot hs
      (fun i x _ => (hb i x).1) (fun i x _ => (hb i x).2)
      (fun K _ _ => hL' K)
  clear hs hb hrot hL hL'

  let B₀ := B'.pull (Prod.mk .limitPoint)
  have hrot₀ : B₀.rotationBundle = P :=
    congrArg (fun R => Bundle.pull R (Prod.mk (FilterLimit.limitPoint : FilterLimit (l : Filter I)))) hr'
  have hB₀ : B₀.Regular ⊤ := fun x => hs₀.b x trivial

  -- Pass the mass accounting to the limit
  let family p := profile o (q.slice p) (B'.pull (Prod.mk p)) (z' ∘ Prod.mk p)
  have he (i) : family (FilterLimit.at i) = ps i := by
    dsimp only [family, ps]
    rw [(hfin i).1, (hfin i).2.1]
  let p₀ := family FilterLimit.limitPoint
  have hp₀ : p₀.Quantized (8 * Real.pi ^ 2) :=
    profile_good h (hq' _) (hor _) hrot₀ hs₀
  have : IsFiniteMeasure p₀.vol := hp₀.finite
  have : NullSingletonClass p₀.vol := (q.slice FilterLimit.limitPoint).metric.volumeMeasure_nullSingletonClass
  have hconv (K : Set X) (hK : IsCompact K) (hKD : K ⊆ Dᶜ) (n : Node) :
      Tendsto (fun i => ∫ x in K, (ps i).density M n x ∂(ps i).vol) l
        (𝓝 (∫ x in K, p₀.density M n x ∂p₀.vol)) := by
    have hc : Continuous (fun p => ∫ x in K, (family p).density M n x ∂(family p).vol) :=
      continuous_den hP hq hK (B := B') (z := z')
        (fun a ha => goodAt hD hs' a (hKD ha)) o M n
    simpa only [he] using FilterLimit.continuous_iff.mp hc
  have hlow (x) (hx : x ∈ D) (K) (hK : IsCompact K) (hm : K ∈ 𝓝 x) :
      ∀ᶠ i in (l : Filter I), Compactness.ε ρ ≤ (ps i).energy K :=
    (hconc x hx K hK (fun _ _ => trivial) hm).mono fun i hi =>
      le_of_le_of_eq hi (energy_profile o _ _ _ K).symm
  obtain ⟨hle, heq⟩ := EnergyProfile.charge_limit hp hp₀ (hD.measure_zero _) inferInstance
    hM hv hconv hA (Compactness.ε_pos ρ) hlow
  have hk₀ : charge o B₀.adjointGaugeBundle ≤ target := by
    obtain ⟨i, hi⟩ := hle.exists
    exact hi.trans (hk i)

  -- Canonicalize
  obtain ⟨B₁, u, hcanon, hB₁, hr₁, hu⟩ := h.rep B₀ hB₀ hrot₀ hk₀
  have hk₁ := charge_iso h.orient hB₀ hB₁ hu
  have hq₀ : (q.slice FilterLimit.limitPoint).RegularBackgroundOn B₀.rotationBundle ρ univ := hrot₀ ▸ hq' _
  have hs₁ := hs₀.act isOpen_univ hq₀ hB₁.regularOn (hr₁.trans hrot₀.symm)
    (fun x _ => hu.1 x) hu.2
  refine ⟨B₁, _, _, hcanon, hr₁, hk₁ ▸ hk₀, hs₁, ?_, D, hD, ?_, ?_⟩
  · rw [← hk₁]
    exact hle
  · rw [← funext (fun i => (hfin i).1), ← funext (fun i => (hfin i).2.1)]
    exact convOff hr' (z := z') (fun x hx => goodAt hD hs' (.limitPoint,x) hx) hB₁ hu
  · rw [← hk₁]
    exact heq

end Yamabe.Continuation.PerturbedEquations.Compactness.Uhlenbeck

end

end OAI
