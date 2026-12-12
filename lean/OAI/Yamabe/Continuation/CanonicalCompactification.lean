module

public import OAI.Yamabe.Continuation.PerturbedEquation
public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
import OAI.Yamabe.Continuation.ConfigurationSources
import OAI.Yamabe.Continuation.ProbeEvaluation
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.Smoothing
import OAI.Yamabe.Gauge.FamilyRegularity
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.FamilyParameters
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Continuation.ObservationExistence
import OAI.Yamabe.Continuation.PerturbedCompactness
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Monopole.NodeInvariants
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity
import Mathlib.Tactic.Choose
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
The stabilized equations over the charge representatives admit a compactification.
-/

namespace OAI

noncomputable section

namespace Yamabe.Continuation.PerturbedEquations.CompactificationProof
open Filter Topology Manifolds Sobolev Gauge Monopole RoundSphere Clutching ResolventProbe

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
variable {m : ℕ} [HighOrder m] {L : Type} [Fintype L]

/-! ## Becoming smooth -/

section
variable {q : Equation X} {g : L → Source P} {w : L → ℝ}

private theorem rk_val_sum {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : (A → E) → Prop} [HilbertSections.Linear p] (f : L → HilbertSections p) :
    (∑ i, f i).val = ∑ i, (f i).val :=
  map_sum (⟨⟨HilbertSections.val, HilbertSections.val_zero⟩, HilbertSections.val_add⟩ : HilbertSections p →+ (A → E)) f _

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
/-- Switch between Sobolev and raw equations. -/
theorem forced_iff (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    (x : ConfigurationSpace B (m + 1)) :
    forced g q w x = 0 ↔ perturb g q w B (configuration x) = 0 := by
  subst P
  rw [← HilbertSections.val_injective.eq_iff, HilbertSections.val_zero]
  have hB : B.Regular ⊤ := Fact.out
  simp only [forced, perturb, HilbertSections.val_add, Q_val B m hq, rk_val_sum, HilbertSections.val_smul,
    Source.configurationOperator_val _ hB rfl hq]

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem act_solve (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    {x : ConfigurationSpace B (m + 1)}
    (hx : forced g q w x = 0) (a : SobolevGaugeGroup B (m + 2)) :
    forced g q w ((configurationAction B (m + 1)).act a x) = 0 := by
  subst P
  have h : (outputRepresentation B m).lin a (forced g q w x) = 0 := by rw [hx, map_zero]
  simpa only [forced, map_add, map_sum, map_smul, Q_act B m hq,
    Source.configurationOperator_equivariant _ rfl hq] using h

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem lift_solve (hr : B.rotationBundle = P) (hq : q.RegularBackground P) {c : Configuration X}
    (hc : SobolevConfig B (m + 1) c) (hs : perturb g q w B c = 0) :
    B.equationTarget.SobolevSection (m + 1) (q.operator B c) := by
  unfold perturb at hs
  rw [eq_neg_of_add_eq_zero_left hs]
  change _ ∈ HilbertSections.submodule (B.equationTarget.SobolevSection (m + 1))
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ((g i).sobolev_eval Fact.out hr hq hc))

/-- Orbit represented by `c`. Only intended when `c` has Sobolev regularity. -/
def orbit (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]
    (c : Configuration X) :
    (configurationAction B (m + 1)).OrbitSpace :=
  (configurationAction B (m + 1)).orbitProjection (toConfigurationSpace B (m + 1) c)

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
/-- Every solution orbit has a smooth representative.
Use gauge regularity: it's enough to check that for each representative
of order n+1 (n ≥ m), the unforced residual is also of order n+1,
one better than usual. This is `lift_solve`: the residual equals
the negative of the probe terms, which have this regularity. -/
theorem smooth_rep (hr : B.rotationBundle = P) (hq : q.RegularBackground P)
    {z : (configurationAction B (m + 1)).OrbitSpace} (hz : SolvesPerturbedEquation g q w z) :
    ∃ c : Configuration X, B.SmoothConfig ⊤ c ∧ orbit B m c = z ∧ perturb g q w B c = 0 := by
  obtain ⟨x, rfl, hx⟩ := hz
  have solve (a : SobolevGaugeGroup B (m + 2)) :=
    (forced_iff hr hq _).1 (act_solve hr hq hx a)
  have freq := smooth_of_relift (q := q) (hr.symm ▸ hq) x (fun n hn a hc => by
    let : HighOrder n := ⟨(high_order m).trans hn⟩
    exact lift_solve hr hq hc (solve a))
  obtain ⟨a, ha⟩ := freq.exists
  refine ⟨_, ha, ?_, solve a⟩
  rw [orbit, toConfigurationSpace_cfg, AffineAction.q_act]

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
theorem orbit_forced (hr : B.rotationBundle = P) (hq : q.RegularBackground P) {c : Configuration X}
    (hc : B.SmoothConfig ⊤ c) (hs : perturb g q w B c = 0) :
    SolvesPerturbedEquation g q w (orbit B m c) := by
  refine ⟨_, rfl, ?_⟩
  rwa [forced_iff hr hq, config_toConfigurationSpace (sobolevConfig_of_xSm hc)]

end

/-! ## Smooth convergence gives strong quotient convergence -/

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
/-- Smooth gauge transformations don't change the orbit. -/
theorem orbit_eq {c d : Configuration X} (hc : B.SmoothConfig ⊤ c)
    {a : X → SpinGaugeGroup} (ha : B.Gauge B ⊤ a) (hd : B.act B a c = d) :
    orbit B m c = orbit B m d := by
  let b : SobolevGaugeGroup B (m + 2) :=
    ⟨a, SobolevGaugeGroup.sobolevGauge_of_smooth B (m + 2) ha.2 (ha.1.of_le le_top)⟩
  apply (configurationAction B (m + 1)).q_eq_q.mpr
  refine ⟨b, ?_⟩
  have h : configuration ((configurationAction B (m + 1)).act b (toConfigurationSpace B (m + 1) c)) = d := by
    rw [config_configurationAction_act, config_toConfigurationSpace (sobolevConfig_of_xSm hc)]
    exact hd
  rw [← h, toConfigurationSpace_cfg]

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
theorem orbit_tendsto {I : Type} {l : Filter I} {c : I → Configuration X} {c₀ : Configuration X}
    (hc : ∀ i, B.SmoothConfig ⊤ (c i))
    (h : Compactness.GaugeConvergenceOff l (fun _ => B) c B c₀ ∅) :
    Tendsto (fun i => orbit B m (c i)) l (𝓝 (orbit B m c₀)) := by
  obtain ⟨U, V, d, hU, -, hm, hV, hd₀, hd, heav⟩ :=
    h Set.univ isCompact_univ (by simp)
  have eU : U = Set.univ := Set.univ_subset_iff.mp hU
  subst U
  -- After gauge transformations we have global smooth convergence:
  -- c' extends to the leafwise-smooth d near the extra fiber.
  let c' : I → Configuration X := fun i x => d (.at i, x)
  have ext : FilterLimit.extend (l := l) c' c₀ = fun p x => d (p, x) := by
    funext p x
    cases p with
    | limitPoint => exact (hd₀ (Set.mem_univ x)).symm
    | «at» => rfl
  have hx (x : X) : B.ConfigFamilyAt ⊤ (FilterLimit.extend c' c₀) (.limitPoint : FilterLimit l) x := by
    rw [ext]
    have hxa := hd.smoothConfigAt (x := (.limitPoint, x))
      ((hV.prod isOpen_univ).mem_nhds ⟨hm, Set.mem_univ x⟩)
    exact ⟨Bundle.connectionFamilyWithin_param_iff_smoothConnectionWithin.mpr hxa.A, hxa.v⟩
  -- Hence strong convergence. Return to the original representatives in the quotient.
  have ht : Tendsto (fun i => orbit B m (c' i)) l (𝓝 (orbit B m c₀)) :=
    ((configurationAction B (m + 1)).continuous_q.tendsto _).comp (tendsto_toConfigurationSpace Fact.out _ hx)
  refine ht.congr' (heav.mono ?_)
  rintro i ⟨a, ha, har, e⟩
  exact (orbit_eq (hc i) ⟨fun _ => ha.smoothBundleMapAt univ_mem, har⟩
    (funext fun x => e (Set.mem_univ x))).symm

/-! ## The trilinear spinor is present -/

omit [ConnectedSpace X] in
theorem tri_nonzero (hr : B.rotationBundle = P)
    {q : Equation X} (hq : q.RegularBackground P) (hk : charge q.solderForm.orient B.adjointGaugeBundle ≤ target)
    {g : L → Source P} {w : L → ℝ} {x : ConfigurationSpace B (m + 1)} (hs : forced g q w x = 0) :
    x ∈ trilinearLocus B (m + 1) := by
  by_contra hx
  subst P
  have hB : B.Regular ⊤ := Fact.out
  -- Without trilinear spinor the forcing terms vanish.
  have hz : monopoleMap B q m x = 0 := by
    simpa only [forced, Source.configurationOperator_zero _ hB rfl hq hx, smul_zero, Finset.sum_const_zero,
      add_zero] using hs
  have hop := (Q_eq_zero_iff B m hq x).mp hz
  -- We'll contradict Chern-Weil by showing F⁺ vanishes at node C.
  apply (negative_of_le_target hk 2).not_ge
  have hr : B.rotationBundle.Regular ⊤ := hB.push SpinGaugeGroup.rot
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun y => hq.solder y (Set.mem_univ y)
  have hadj : B.adjointGaugeBundle.Regular ⊤ := hB.push SpinGaugeGroup.adj
  apply charge_nonneg_of_Fplus_zero hr hθ hadj (xSm_cfg x).A
  intro y
  have hv : Spinor.tri ((configuration x).v y) = 0 := by
    by_contra h
    exact hx ⟨y, h⟩
  change DualityComponents.node (some 2) (q.FplusWithin B (configuration x).A Set.univ y) = 0
  -- Use pointwise equivariance of the curvature prescription:
  -- the C factor fixes the input and has no fixed vectors in its own adjoint (except zero).
  rw [((q.operatorWithin_eq_zero B (configuration x) Set.univ y).mp (congrFun hop y)).1]
  apply SpinGaugeGroup.selfDual_node_zero_of_fixed
  intro s
  rw [← hq.prescription.eqv y (Set.mem_univ y) _ _, SpinGaugeGroup.pos_node_C_fixed s hv]

/-! ## Observations on canonical bundles -/

local notation "K" => Fin 3 → ℤ

section
variable {r : ChargeRepresentatives P} (G : Observations.SeparatingFamily P (Set.range r.representative) m)

/-- SeparatingFamily readings descended to orbits. -/
def obs (k : K) : Orbit r m k → ℕ → ℝ :=
  Quotient.lift (fun x : ConfigurationSpace (r.representative k) (m + 1) => G.values (r.representative k) (configuration x)) (by
    rintro x _ ⟨a, rfl⟩
    exact (G.invariant (r.rotationBundle_representative k) a x).symm)

omit [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
theorem continuous_obs (k : K) : Continuous (obs G k) := by
  have h : IsQuotientMap (configurationAction (r.representative k) (m + 1)).orbitProjection := isQuotientMap_quotient_mk'
  exact h.continuous_iff.mpr (G.continuous (r.rotationBundle_representative k))

omit [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
theorem obs_orbit (k : K) {c : Configuration X} (hc : (r.representative k).SmoothConfig ⊤ c) :
    obs G k (orbit (r.representative k) m c) = G.values (r.representative k) c :=
  congrArg (G.values (r.representative k)) (config_toConfigurationSpace (sobolevConfig_of_xSm (m := m + 1) hc))

omit [ConnectedSpace X] in
/-- Bundle classification provides the setting for compactness. -/
theorem setting (r : ChargeRepresentatives P) :
    Compactness.ChargeHypotheses P r.θ.orient (· ∈ Set.range r.representative) where
  regular_bundle := r.regularBundle
  orient := r.solder.orient
  charge_mem_lattice _ hB _ := r.charge_mem_lattice hB
  rep _ hB hr _ := by
    obtain ⟨k, a, ha⟩ := r.exists_gauge_equiv_representative hB hr
    exact ⟨_, a, ⟨k, rfl⟩, r.regular_representative k, r.rotationBundle_representative k, ha⟩

omit [ConnectedSpace X] in
/-- Observations separate solutions. Indeed for smooth representatives,
matching observations give a smooth gauge isomorphism; so charges agree
and we can apply `orbit_eq`. -/
theorem separates {q : Equation X} (hq : q.RegularBackground P)
    {g : L → Source P} {w : L → ℝ} {k k' : K}
    {z : Orbit r m k} {z' : Orbit r m k'}
    (hz : SolvesPerturbedEquation g q w z) (hz' : SolvesPerturbedEquation g q w z')
    (he : obs G k z = obs G k' z') :
    k = k' ∧ HEq z z' := by
  obtain ⟨c, hc, rfl, -⟩ := smooth_rep (r.rotationBundle_representative k) hq hz
  obtain ⟨c', hc', rfl, -⟩ := smooth_rep (r.rotationBundle_representative k') hq hz'
  rw [obs_orbit G k hc, obs_orbit G k' hc'] at he
  obtain ⟨a, ha, hd⟩ := G.separates (r.regular_representative k) (r.regular_representative k')
    (r.rotationBundle_representative k) (r.rotationBundle_representative k') hc hc' ⟨k, rfl⟩ he
  have e : k = k' := by
    rw [← ofTriple_inj, ← r.charge_representative rfl, ← r.charge_representative rfl]
    exact charge_eq_of_smoothBundleMap Rn.finrank (setting r).orient
      ((r.regular_representative k).push SpinGaugeGroup.adj) ((r.regular_representative k').push SpinGaugeGroup.adj)
      ((ha.1.push SpinGaugeGroup.adj).of_le le_top)
  subst k'
  exact ⟨rfl, heq_of_eq (orbit_eq hc ha hd)⟩

end

/-! ## Limits -/

section
variable {r : ChargeRepresentatives P} {q : ℝ → Equation X}
  (hq : Equation.RegularFamily P q) (ho : ∀ t, (q t).solderForm.orient = r.θ.orient) (hm : UniformMaximumBound P q)
  {g : L → Source P} {I : Type} {l : Ultrafilter I}
  {t : I → ℝ} {w : I → L → ℝ} {t₀ : ℝ} {w₀ : L → ℝ}
  (ht : Tendsto t l (𝓝 t₀)) (hw : Tendsto w l (𝓝 w₀))

include hq ho hm ht hw

/-- After smoothing, we have an ultralimit with smooth convergence modulo
gauge off a finite set D. If the charge is constant including at the
limit, then D is empty. -/
theorem smooth_limit {k : I → K} {z : (i : I) → Orbit r m (k i)}
    (hk : ∀ i, k i ≤ targetCharges)
    (hs : ∀ i, SolvesPerturbedEquation g (q (t i)) (w i) (z i)) :
    ∃ (k₀ : K) (c : I → Configuration X) (c₀ : Configuration X) (D : Set X),
      (∀ᶠ i in l, k₀ ≤ k i) ∧
      (∀ i, (r.representative (k i)).SmoothConfig ⊤ (c i)) ∧
      (∀ i, orbit (r.representative (k i)) m (c i) = z i) ∧
      (r.representative k₀).SmoothConfig ⊤ c₀ ∧
      SolvesPerturbedEquation g (q t₀) w₀ (orbit (r.representative k₀) m c₀) ∧
      D.Finite ∧
      Compactness.GaugeConvergenceOff l (fun i => r.representative (k i)) c (r.representative k₀) c₀ D ∧
      ((∀ i, k₀ = k i) → D = ∅) := by
  choose c hc he hsol using fun i =>
    smooth_rep (r.rotationBundle_representative (k i)) (hq.apply (t i) r.regularBundle) (hs i)
  have hchg (i) : charge r.θ.orient (r.representative (k i)).adjointGaugeBundle ≤ target := by
    rw [r.charge_representative rfl, ofTriple_le_target]
    exact hk i
  obtain ⟨_, c₀, ⟨k₀, rfl⟩, -, -, -, hc₀, hsol₀, hle, D, hD, hconv, hd⟩ :=
    FinitePerturbation.compact (B := fun i => r.representative (k i)) (setting r) hq ho hm ht hw
      (fun i => r.regular_representative _) (fun i => r.rotationBundle_representative _) hchg hc hsol
  simp only [r.charge_representative rfl, ofTriple_le] at hle
  refine ⟨k₀, c, c₀, D, hle, hc, he, hc₀,
    orbit_forced (r.rotationBundle_representative _) (hq.apply t₀ r.regularBundle) hc₀ hsol₀, hD, hconv, ?_⟩
  intro e
  apply hd
  apply Frequently.of_forall
  intro i
  rw [e i]

theorem charges {k : I → K} {z : (i : I) → Orbit r m (k i)}
    (hk : ∀ i, k i ≤ targetCharges)
    (hs : ∀ i, SolvesPerturbedEquation g (q (t i)) (w i) (z i)) :
    ∃ k₁, ∀ᶠ i in l, k i = k₁ := by
  classical
  obtain ⟨k₀, _, _, _, hle, -⟩ := smooth_limit hq ho hm ht hw hk hs
  -- Eventually k i lies in a finite interval, so it's eventually constant.
  have : ∃ k₁ ∈ Set.Icc k₀ targetCharges, ∀ᶠ i in l, k i = k₁ := by
    apply (Ultrafilter.eventually_exists_mem_iff (f := l) (P := fun k₁ i => k i = k₁)
      (Set.finite_Icc _ _)).mp
    exact hle.mono fun i hi => ⟨k i, ⟨hi, hk i⟩, rfl⟩
  obtain ⟨k₁, -, e⟩ := this
  exact ⟨k₁, e⟩

theorem converges (G : Observations.SeparatingFamily P (Set.range r.representative) m)
    {k : K} {z : I → Orbit r m k}
    (hk : k ≤ targetCharges)
    (hs : ∀ᶠ i in l, SolvesPerturbedEquation g (q (t i)) (w i) (z i)) :
    (∃ z₀ : Orbit r m k, SolvesPerturbedEquation g (q t₀) w₀ z₀ ∧ Tendsto z l (𝓝 z₀)) ∨
    (∃ k₀ < k, ∃ z₀ : Orbit r m k₀,
      SolvesPerturbedEquation g (q t₀) w₀ z₀ ∧ Tendsto (obs G k ∘ z) l (𝓝 (obs G k₀ z₀))) := by
  -- Patch to a family of solutions everywhere.
  classical
  obtain ⟨i₁, hi₁⟩ := hs.exists
  let p i := SolvesPerturbedEquation g (q (t i)) (w i) (z i)
  let j i := if p i then i else i₁
  have ej : ∀ᶠ i in l, j i = i := hs.mono fun _ hi => ite_eq_left hi
  have hj : Tendsto j (l : Filter I) l := tendsto_id.congr' (ej.mono fun _ h => h.symm)
  have hs' (i) : SolvesPerturbedEquation g (q (t (j i))) (w (j i)) (z (j i)) := by
    unfold j
    split
    · assumption
    · exact hi₁
  -- Now take an ultralimit via smooth representatives.
  obtain ⟨k₀, c, c₀, D, hle, hc, he, hc₀, hsol, hD, hconv, hd⟩ :=
    smooth_limit hq ho hm (ht.comp hj) (hw.comp hj)
      (k := fun _ => k) (z := fun i => z (j i)) (fun _ => hk) hs'
  have he' : ∀ᶠ i in l, orbit (r.representative k) m (c i) = z i :=
    ej.mono fun i hi => (he i).trans (congrArg z hi)
  obtain ⟨_, (hle : k₀ ≤ k)⟩ := hle.exists
  rcases hle.eq_or_lt with e | hlt
  · -- No charge drop: convergence is global.
    subst k₀
    rw [hd (fun _ => rfl)] at hconv
    left
    exact ⟨_, hsol, (orbit_tendsto hc hconv).congr' he'⟩
  · -- Strict charge drop: retain only convergence of readings.
    right
    refine ⟨_, hlt, _, hsol, ?_⟩
    rw [obs_orbit G k₀ hc₀]
    refine (G.tendsto (B := fun _ => r.representative k)
      (fun _ => r.regular_representative k) (fun _ => r.rotationBundle_representative k) hc
      (r.regular_representative k₀) (r.rotationBundle_representative k₀) hc₀ hD hconv).congr' ?_
    exact he'.mono fun i hi =>
      (obs_orbit G k (hc i)).symm.trans (congrArg (obs G k) hi)

end

/-! ## Putting it together -/

public theorem exists_compactification (r : ChargeRepresentatives P) (q : ℝ → Equation X)
    (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = r.θ.orient)
    (hm : UniformMaximumBound P q)
    (m : ℕ) [HighOrder m] :
    Nonempty (Compactification r q m) := by
  obtain ⟨G⟩ := Observations.exists_separatingFamily m r.regularBundle (Set.countable_range r.representative)
  exact ⟨{
    obs := obs G
    continuous_obs := continuous_obs G
    eq_charge := fun hz hz' he =>
      (separates G (hq.apply _ r.regularBundle) hz hz' he).1
    eq_sol := fun hz hz' he =>
      eq_of_heq (separates G (hq.apply _ r.regularBundle) hz hz' he).2
    charges := fun _ => fun ht hw hk hs => charges hq ho hm ht hw hk hs
    converges := fun _ => fun ht hw hk hs => converges hq ho hm ht hw G hk hs
    mem_trilinearLocus := by
      intro L _ g t w k x hk hs
      refine tri_nonzero (r.rotationBundle_representative k) (hq.apply t r.regularBundle) ?_ hs
      rwa [ho t, r.charge_representative rfl, ofTriple_le_target]
  }⟩

end Yamabe.Continuation.PerturbedEquations.CompactificationProof

end

end OAI
