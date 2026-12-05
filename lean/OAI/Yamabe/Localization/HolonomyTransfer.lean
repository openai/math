module

public import OAI.Yamabe.Localization.AnnulusJacobian
public import OAI.Yamabe.Manifolds.TorusPushforward
import OAI.Yamabe.Localization.AnchoredHolonomy
import OAI.Yamabe.Localization.HolonomyFrameStrip
import OAI.Yamabe.Localization.HolonomyRadial
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Localization.DensityRegularity
import OAI.Yamabe.Localization.CutoffProperties
import OAI.Yamabe.TorusCap.BoundaryHolonomyLoopIdentities
import OAI.Yamabe.Localization.RadialStripSampling

namespace OAI

/-!
# Holonomy transfer estimate

Conditional here on basic volume facts about corridors, provided separately.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
namespace Yamabe.Localization.Holonomy.Transfer
open Filter Topology Set MeasureTheory
open Manifolds Monopole TorusCap Energy
open Real (exp)
open scoped Yamabe.NormedInstances

open TopologicalSpace in
@[expose] public def VolumeFacts : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
    [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤]
    {o : Orientation X} {b : HybridGeometry X} {R : ℝ} {c : TorusAnnulus X},
    c.Valid o b R → b.g.SmoothMetric ⊤ →
    ContinuousOn c.jacobian c.domain ∧
    ∀ D : X → ℝ, Continuous D → (∀ x, 0 ≤ D x) → Integrable D b.g.volumeMeasure →
      (∫ x in c.domain, c.jacobian x * D (c.parametrization x)) ≤ ∫ x, D x ∂b.g.volumeMeasure

local instance : IsProbabilityMeasure (volume : Measure Tor3) := by
  rw [volume_unitAddTorus]
  infer_instance

section envelope
venue X E4
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
  {L ε R A C t : ℝ} {c : TorusAnnulus X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma span (hc : c.Valid o b R) : c.innerRadius < c.outerRadius := by
  linarith [hc.innerRadius_pos, hc.innerRadius_le]

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma anchor_sub (hc : c.Valid o b R) : c.outerBand ⊆ interior c.domain :=
  interior_maximal
    (fun _ hx => ⟨⟨hc.innerRadius_le.trans hx.1.1.le, hx.1.2.le⟩, hx.2⟩)
    (isOpen_Ioo.prod isOpen_univ)

private structure CostMajorant (b : HybridGeometry X) (q : Equation X) (B : Bundle X SpinGaugeGroup)
    (z : Configuration X) (L R : ℝ) (c : TorusAnnulus X) (g : ℝ × Tor3 → ℝ) : Prop where
  cont : ContinuousOn g c.domain
  pos : ∀ x ∈ c.domain, 0 ≤ g x
  int : (∫ x in c.domain, g x) ≤ scale R L
  anchor (x) : x ∈ c.outerBand →
    regularOrbitDensity b q z (c.parametrization x) ≤ x.1 * g x ∧ q.kineticDensity B z (c.parametrization x) ≤ x.1 * g x
  strip (x) : x ∈ c.domain → ∀ i : Fin 3, i ≠ 0 →
    (‖q.Fplus B z.A (c.parametrization x)‖ + ‖q.Fminus B z.A (c.parametrization x)‖) *
      ‖c.coframe x (1, 0)‖ * ‖c.coframe x (TorusAnnulus.angular i)‖ ≤ g x

private lemma density [CompactSpace X]
    (hr : EstimateHypotheses b o q B z A C t) (hf : EnergyBounds b q B z L ε) (hε : ε ≤ exp (-R)) :
    ∃ D : X → ℝ, Continuous D ∧ (∀ y, 0 ≤ D y) ∧
      Integrable D b.g.volumeMeasure ∧ (∫ y, D y ∂b.g.volumeMeasure) ≤ 4 * exp (-R) ∧
      ∀ y, regularOrbitDensity b q z y ≤ D y ∧ q.kineticDensity B z y ≤ D y ∧
        let f := ‖q.Fplus B z.A y‖^2 + ‖q.Fminus B z.A y‖^2
        f ≤ D y ∨ (f ≤ D y + L^2 ∧ 0 < b.σ y) := by
  let P y := (1 - b.energyCutoff y) * ‖q.Fplus B z.A y‖ ^ 2
  let M y := ‖q.Fminus B z.A y‖ ^ 2
  let GK y := regularOrbitDensity b q z y + q.kineticDensity B z y
  let D y := GK y + (P y + M y)
  have h := hr.regular

  have cp : Continuous P := (continuous_const.sub h.chi).mul (h.sd.pow _)
  have cm : Continuous M := h.asd.pow _
  have cg : Continuous GK := h.regularOrbitDensity.add h.kineticDensity
  have cpm : Continuous (fun y => P y + M y) := cp.add cm
  have cd : Continuous D := cg.add cpm
  have ng (y) : 0 ≤ regularOrbitDensity b q z y := mul_nonneg (b.energyCutoff_nonneg y) (sq_nonneg _)
  have np (y) : 0 ≤ P y := mul_nonneg (sub_nonneg.mpr (b.energyCutoff_le_one y)) (sq_nonneg _)
  have npm (y) : 0 ≤ P y + M y := add_nonneg (np _) (sq_nonneg _)
  have n (y) : 0 ≤ GK y := add_nonneg (ng y) (q.kineticDensity_nonneg B z y)
  rw [← hr.associatedEquation.metric]
  refine ⟨D, cd, fun y => add_nonneg (n y) (npm y), h.integrable cd, ?_, ?_⟩
  · unfold D
    rw [integral_add (h.integrable cg) (h.integrable cpm),
      integral_add (h.integrable cp) (h.integrable cm)]
    unfold GK
    rw [integral_add (h.integrable h.regularOrbitDensity) (h.integrable h.kineticDensity)]
    apply (add_le_add (add_le_add hf.clamp hf.kineticDensity) (add_le_add hf.sd_int hf.asd)).trans
    linarith only [hε, Real.exp_pos (-R)]
  · intro y
    have h1 : GK y ≤ D y := le_add_of_nonneg_right (npm y)
    have h2 : P y + M y ≤ D y := le_add_of_nonneg_left (n y)
    refine ⟨(le_add_of_nonneg_right (q.kineticDensity_nonneg B z y)).trans h1,
      (le_add_of_nonneg_left (ng y)).trans h1, ?_⟩
    rcases le_or_gt (b.σ y) 0 with hσ | hσ
    · left
      have hb := HybridGeometry.energyCutoff_zero (hσ.trans (by norm_num))
      simpa only [P, M, hb, sub_zero, one_mul] using h2
    · right
      have hm : M y ≤ D y := (le_add_of_nonneg_left (np y)).trans h2
      exact ⟨(add_comm _ _).le.trans
        (add_le_add hm (pow_le_pow_left₀ (norm_nonneg _) (hf.sd y) 2)), hσ⟩

private lemma envelope [CompactSpace X] (vol : VolumeFacts) (hR : 0 ≤ R)
    (hr : EstimateHypotheses b o q B z A C t) (hf : EnergyBounds b q B z L ε) (hε : ε ≤ exp (-R))
    (hc : c.Valid o b R) : ∃ g, CostMajorant b q B z L R c g := by
  obtain ⟨D, cd, nd, id, hD, h⟩ := density hr hf hε
  obtain ⟨cj, hj⟩ := vol hc hr.base.g
  have cj' : ContinuousOn (fun x => c.jacobian x * D (c.parametrization x)) c.domain :=
    cj.mul (cd.comp_continuousOn hc.so.continuousOn)
  have hx0 {x} (hx : x ∈ c.domain) := hc.innerRadius_pos.trans_le hx.1.1
  have nj (x) : 0 ≤ c.jacobian x := abs_nonneg _
  let g x := cost R L x.1 (c.jacobian x * D (c.parametrization x))
  refine ⟨g, continuousOn_cost hc.innerRadius_pos cj',
    fun x hx => cost_nonneg (hx0 hx) (mul_nonneg (nj _) (nd _)),
    integral_cost_le volume hc.innerRadius_pos (span hc).le hc.log_le cj' ((hj D cd nd id).trans hD),
    ?_, ?_⟩
  · intro x hx
    have le : D (c.parametrization x) ≤ x.1 * g x :=
      anchor_le (hx0 (interior_subset (anchor_sub hc hx))) (nd _) (by
        rw [show (0.9 : ℝ) = 0.90 by norm_num]
        exact hc.thick x hx)
    exact ⟨(h (c.parametrization x)).1.trans le, (h _).2.1.trans le⟩
  · intro x hx i hi
    exact strip_le hR (hx0 hx) (nj _) (nd _) (hc.distortion x hx i hi)
      ((h _).2.2.imp (fun x => x) fun ⟨h1, h2⟩ => ⟨h1, hc.thin x hx h2⟩)

end envelope

section loops
private def band (i : Fin 3) (y : Tor3) (p : ℝ × ℝ) :=
  (p.1, yLoop (Pi.single i 1) y p.2)

private def latitude (i : Fin 3) (y : Tor3) (r t : ℝ) := band i y (r, t)

variable (i : Fin 3) (y : Tor3) (r : ℝ)

private lemma smooth_band : Smooth ⊤ (band i y) :=
  smooth_fst.prodMk ((smooth_yLoop _ _).comp smooth_snd)

private lemma smooth_latitude : Smooth ⊤ (latitude i y r) :=
  smooth_const.prodMk (smooth_yLoop _ _)

private lemma latitude_zero : latitude i y r 0 = (r, y) := by
  simp [latitude, band]

private lemma latitude_one : latitude i y r 1 = latitude i y r 0 := by
  simp [latitude, band]

private lemma diff_latitude (t : ℝ) :
    Manifolds.diff (latitude i y r) t 1 = TorusAnnulus.angular i := by
  unfold latitude band
  change Manifolds.diff (fun t => (r, yLoop _ y t)) t 1 = _
  rw [diff_prodMk smoothAt_const (smooth_yLoop _ _ _), diff_const]
  refine Prod.ext rfl ?_
  change Manifolds.diff (yLoop _ y) t 1 = Pi.single i 1
  rw [diff_yLoop, one_smul]
  funext j
  by_cases hj : j = i <;> simp [hj]

private lemma diff_band {a b : ℝ} (hab : a < b) {p} (hp : p ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :
    let d := diffWithin (band i y) (Icc a b ×ˢ Icc (0 : ℝ) 1) p
    d (1, 0) = (1, 0) ∧ d (0, 1) = TorusAnnulus.angular i := by
  obtain ⟨r, t⟩ := p
  have hs := (smooth_band i y).of_le (show 1 ≤ (⊤ : ℕ∞) from le_top) (r, t)
  rw [diffWithin_eq_diff hp
    ((uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc hab)).prod
      (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc zero_lt_one))) hs]
  constructor
  · have h : Manifolds.diff (fun s => band i y (s, t)) r 1 = (1, 0) := by
      change Manifolds.diff (fun s => (id s, yLoop _ y t)) r 1 = _
      rw [diff_prodMk smoothAt_id smoothAt_const, diff_id, diff_const]
      rfl
    rw [diff_left hs] at h
    exact h
  · have h : Manifolds.diff (fun s => band i y (r, s)) t 1 = TorusAnnulus.angular i :=
      diff_latitude i y r t
    rw [diff_right hs] at h
    exact h

end loops

section

venue X E4
variable {b : HybridGeometry X} {o : Orientation X} {q : Equation X} {B : Bundle X SpinGaugeGroup} {z : Configuration X}
  {L R A C t : ℝ} {c : TorusAnnulus X} {g : ℝ × Tor3 → ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private lemma sample_envelope (hc : c.Valid o b R) (hg : CostMajorant b q B z L R c g) :
    ∃ (y : Tor3) (r : ℝ), r ∈ Ioo (c.outerRadius / 2) c.outerRadius ∧
      r * g (r, y) ≤ 6 * scale R L ∧
      ∀ i : Fin 3, i ≠ 0 →
        (∫ t in (0 : ℝ)..1, r * g (latitude i y r t)) ≤ 6 * scale R L ∧
        (∫ s in c.innerRadius..r, ∫ t in (0 : ℝ)..1, g (band i y (s, t))) ≤ 3 * scale R L := by
  let e (i : Fin 3) (t : ℝ) :=
    torusQuotient (t • fun j => (((Pi.single i 1 : Fin 3 → ℤ) j : ℤ) : ℝ))
  have he (i) : Continuous (e i) :=
    continuous_torusQuotient.comp (continuous_id.smul continuous_const)
  obtain ⟨y, r, hr, h0, h⟩ := sample volume hc.innerRadius_pos hc.innerRadius_le hg.cont hg.pos hg.int (he 1) (he 2)
  refine ⟨y, r, hr, h0, fun i hi => ?_⟩
  have hi' : i = 1 ∨ i = 2 := by omega
  obtain ⟨hl, hs⟩ := h (e i) (by rcases hi' with rfl|rfl <;> simp)
  refine ⟨?_, (strip_mono hg.cont hg.pos (he i)
    ⟨hc.innerRadius_le.trans hr.1.le, hr.2.le⟩ y).trans hs⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact hl

private def expanded (c : TorusAnnulus X) (k : ℝ × Tor3 → SpinGaugeGroup) : FrameTest X (ℝ × Tor3) :=
  ⟨c.domain, c.parametrization, k⟩

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma expand (hc : c.Valid o b R) (hr : EstimateHypotheses b o q B z A C t)
    {T : FrameTest X Tor3}
    (ht : T.Regular B) (hu : T.dom = univ) (hf : ∀ y, T.f y = c.parametrization (c.innerRadius, y))
    (he : ∀ y v, T.θ q.solderForm y v = c.coframe (c.innerRadius, y) (0, v)) :
    ∃ k, (expanded c k).Regular B ∧ EqOn ((expanded c k).θ q.solderForm) c.coframe c.domain ∧
      ∀ i y, T.holonomy B z (yLoop (Pi.single i 1) y) =
        (expanded c k).holonomy B z (latitude i y c.innerRadius) := by
  obtain ⟨k, h⟩ := FrameTest.extend_radial hr.bundle hr.config hr.associatedEquation.good
    (span hc) hc.so hc.solder (by rw [hr.associatedEquation.metric]; exact hc.metric)
    (by rw [hr.associatedEquation.orient]; exact hc.pos) ht hu (funext hf) he
  let T' := expanded c k
  have ht' : T'.Regular B := h.1
  refine ⟨k, h.1, h.2.1, fun i y => ?_⟩
  rw [← h.2.2]
  exact ht'.holonomy_pull (p := fun y => (c.innerRadius, y)) (smooth_const.prodMk smooth_id)
    (fun _ => ⟨⟨le_rfl, (span hc).le⟩, mem_univ _⟩) (smooth_yLoop _ _).smoothOn z

end

private lemma rates (L K : ℝ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ R in atTop, exp (-0.01 * R) ≤ δ ∧ 6 * scale R L ≤ δ ∧ K * (3 * scale R L) ≤ η / 2 :=
  ((tendsto_neg_exp (d := -0.01) (by norm_num)).eventually (ge_mem_nhds hδ)).and
    ((((tendsto_scale L).const_mul 6).eventually
      (ge_mem_nhds (by simpa only [mul_zero] using hδ))).and
      ((((tendsto_scale L).const_mul 3).const_mul K).eventually
        (ge_mem_nhds (by simpa only [mul_zero] using half_pos hη))))

public theorem small_of_volume (vol : VolumeFacts) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R in atTop, SmallOnAnnulus L η R := by
  obtain ⟨δ, hδ, anchor⟩ := FrameTest.anchor L (half_pos hη)
  obtain ⟨K, hK, strip⟩ := FrameTest.strip
  filter_upwards [eventually_ge_atTop (0 : ℝ), rates L K hη hδ]
    with R hR ⟨hexp, hloop, hstrip⟩
  intro X _ _ _ _ _ _ _ _ _ _ _ o b q B z A C t ε c Tor
    ready faint hε hc ht hu hf he
  obtain ⟨g, hg⟩ := envelope vol hR ready faint hε hc
  obtain ⟨y, r, hr, hpoint, hcost⟩ := sample_envelope hc hg
  obtain ⟨k, hT, hτ, htor⟩ := expand hc ready ht hu hf he
  let T := expanded c k
  refine ⟨y, fun i hi => ?_⟩
  obtain ⟨hcost1, hcost2⟩ := hcost i hi

  let H s := dist (T.holonomy B z (latitude i y s)) 1
  have ha : H r ≤ η / 2 := by
    have hlat (u) : latitude i y r u ∈ c.outerBand := ⟨hr, mem_univ _⟩
    have hdom (u) := anchor_sub hc (hlat u)
    have hsm := smooth_latitude i y r
    have hw : ContinuousOn (fun u => r * g (latitude i y r u)) (Icc 0 1) :=
      continuousOn_const.mul (hg.cont.comp hsm.continuous.continuousOn
        (fun u _ => interior_subset (hdom u)))
    refine anchor ready hT (fun x hx => (hc.pos x hx).isInvertible)
      hsm (fun u _ => hdom u) (latitude_one i y r)
      (fun u _ => hc.calibratedBand _ (hlat u)) ?_ ?_ faint.spin ?_ hw
      (fun u _ => (hg.anchor _ (hlat u)).2) (hcost1.trans hloop)
    · intro u _
      rw [diff_latitude]
      exact ((hc.tiny _ (hlat u) i hi).mono hexp).congr_of_eventuallyEq EventuallyEq.rfl
        (Eventually.mono (mem_interior_iff_mem_nhds.mp (hdom u)) fun _ hx => hτ hx)
    · intro u _
      rw [hτ (interior_subset (hdom u)), diff_latitude]
      exact hc.speed _ (hlat u) i hi
    · rw [latitude_zero]
      exact (hg.anchor (r, y) ⟨hr, mem_univ _⟩).1.trans (hpoint.trans hloop)

  have hs : |H r - H c.innerRadius| ≤ η / 2 := by
    have hlt := hc.innerRadius_le.trans_lt hr.1
    have hm : MapsTo (band i y) (Icc c.innerRadius r ×ˢ Icc 0 1) c.domain :=
      fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans hr.2.le⟩, mem_univ _⟩
    have hw := hg.cont.comp (smooth_band i y).continuous.continuousOn hm
    refine le_trans (strip ready.bundle ready.config ready.associatedEquation.good hT hlt.le
      (smooth_band i y).smoothOn hm (fun _ _ => latitude_one _ _ _)
      (fun _ => Commute.one_left _) hw ?_)
      ((mul_le_mul_of_nonneg_left hcost2 hK.le).trans hstrip)
    intro p hp
    dsimp only
    rw [hτ (hm hp), (diff_band i y hlt hp).1, (diff_band i y hlt hp).2]
    exact hg.strip _ (hm hp) i hi
  rw [htor]
  change H c.innerRadius ≤ η
  linarith only [ha, (abs_le.mp hs).1]

end Yamabe.Localization.Holonomy.Transfer

end

end OAI
