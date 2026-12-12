module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskConstruction
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DensityUniqueness
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PlaneMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Axes
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules

/-!
# The price of disk fields

Uses the deck area formulas of SurfaceMetric and the centered lifts (Bridge).
Our span adapter is very close to the direction in SurfaceMetric.Crowd span_global;
cf also planned HodgeBounds fee work for tension/Lipschitz.
And `eye_deriv` follows QuotientMetricDescent.coord_analytic and QuotientMetricDescent.isom_pull.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter SurfaceMetric MeasureTheory Set SurfaceEnergy
open scoped Matrix.Norms.Frobenius Topology UpperHalfPlane MatrixGroups ENNReal Cabin

/-! ## Pricing from tile densities -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

section

variable {k : Kind} {p : k.Plane → S} {g : ConformalMetric S} {X : Type*}

lemma span_lip [PseudoMetricSpace X] [Keel] (hp : Model k p) (hg : Fits k p g)
    {f : k.Plane → X} {L} (hf : LipschitzWith L f) :
    ∃ r : Depth S, r.Span g p f := by
  have := QuotientMetricDescent.connected k
  have : Nonempty S := Nonempty.map p inferInstance
  obtain ⟨r,hr⟩ := Depth.exists_ge g L
  refine ⟨r, fun x => (ConformalMetric.pitch_tension (((Keel.mile hp hg).local_eq x).mono fun _ => Eq.symm)).mp ?_⟩
  exact (pitch_of_lipschitzOnWith (hf.lipschitzOnWith) univ_mem).mono (hr _)

/-- The cost density in every tile is a constant times the area density. -/
structure SymmetricFieldCost [MetricSpace X] (B : Form X) (f : k.Plane → X) (A : ℝ) : Prop where
  lip : Lip f
  nonneg : 0 ≤ A
  density (c : Tile k.Plane) :
    ∀ᵐ z ∂volume.restrict c.source, B.cost (f ∘ c) z = A * QuotientMetricDescent.rate c z ^ 2

lemma SymmetricFieldCost.fee [MetricSpace X] [Keel] [MeasurableSpace S] [BorelSpace S]
    {B : Form X} {f : k.Plane → X} {A : ℝ}
    (h : SymmetricFieldCost B f A) (hp : Model k p) (hg : Fits k p g) :
    B.J p f = A * g.area.real univ := by
  have hc := hp.cover.isLocalHomeomorph
  obtain ⟨G,hG⟩ := Keel.plane_gown k
  have ta := (Keel.pull hg hG).tints_area hp.hol hc
  have paste : HasPaste B.cost p f (ENNReal.ofReal A • g.area) := by
    intro c s hs hm hi
    rw [Measure.smul_apply, smul_eq_mul, ta c hm hs hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae_restrict_of_subset hs (h.density c)] with z hz e
    rw [ConformalMetric.dye, QuotientMetricDescent.stretch hG c (hs hz), e, ENNReal.ofReal_mul h.nonneg]
  have : B.bill p f = _ := paste.paste.tints.unique paste.tints hc hp.surj
  rw [Form.J,this,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h.nonneg,Measure.real]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Dial.bill_turn (D : Dial E) (x y : E) (a b : ℝ) :
    D.bill (a • x + b • y) (a • y - b • x) = (a^2 + b^2) * D.bill x y := by
  have e := D.alt (x + y)
  simp [D.alt] at e
  simp [bill,D.alt]
  linear_combination -(b ^ 2) * e

lemma Dial.bill_complex (D : Dial E) (L : ℂ →L[ℝ] E) (z : ℂ) :
    D.bill (L z) (L (Complex.I * z)) = ‖z‖^2 * D.bill (L 1) (L Complex.I) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← D.bill_turn]
  simp only [← map_smul, ← map_add, ← map_sub]
  congr 2
  · simp [Complex.real_smul]
  · apply Complex.ext <;> simp [Complex.real_smul]

end

/-! ## Centered local plane coordinates -/

local notation "I₀" => UpperHalfPlane.I
local notation "Sl" => SL(2, ℝ)
namespace Rotation

def glide (c : Tile ℍ) (z : ℂ) : Sl := (c z).toSL2R⁻¹

def eye (c : Tile ℍ) (z : ℂ) : ℂ → ℂ :=
  fun w => aperture ((glide c z • c w : ℍ) : ℂ)

variable (R : Rotation)
include R

lemma eye_center (c : Tile ℍ) (z : ℂ) : eye c z z = 0 := by
  have h : glide c z • c z = I₀ := inv_smul_eq_iff.mpr (c z).toSL2R_smul_I.symm
  simpa [eye,h] using R.center

lemma eye_deriv (c : Tile ℍ) {z : ℂ} (hz : z ∈ c.source) :
    AnalyticAt ℂ (eye c z) z ∧
      ‖deriv (eye c z) z‖ = QuotientMetricDescent.rate (k := .hyp) c z / 2 := by
  let f : ℂ → ℍ := fun w => glide c z • c w
  have hf : HolAt f z := (Axis.smul_hol _ _).comp z (c.hol hz)
  let F := Kind.hyp.coord ∘ f
  have hF : AnalyticAt ℂ F z := holAt_iff_analyticAt.mp ((QuotientMetricDescent.coord_hol .hyp _).comp z hf)
  obtain ⟨a,b⟩ := R.aperture_hol (show 0 < (F z).im from (f z).2)
  rw [show aperture (F z) = 0 from R.eye_center c z] at b
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    div_one] at b
  refine ⟨a.comp hF, ?_⟩
  have e : QuotientMetricDescent.rate (k := .hyp) c z = QuotientMetricDescent.rate (k := .hyp) f z :=
    tendsto_nhds_unique (QuotientMetricDescent.tendsto_rate (c.hol hz)) (by
      refine (QuotientMetricDescent.tendsto_rate (k := .hyp) hf).congr' (.of_forall fun w => ?_)
      exact congrArg (· / _) ((isometry_smul ℍ (glide c z)).dist_eq (c w) (c z)))
  rw [e]
  change ‖deriv (aperture ∘ F) z‖ = (F z).im⁻¹ * ‖deriv F z‖ / 2
  rw [deriv_comp z a.differentiableAt hF.differentiableAt, norm_mul, ← b]
  ring

variable [Digit] {A : Arena} {t : Therm} [A.FlagInterpolation] [A.Fold]

def track (c : Tile ℍ) (z : ℂ) : ℂ →L[ℝ] Two :=
  Boom.pull.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (eye c z) z)).restrictScalars ℝ)

variable {a b : ComplexState A t Unit} {B : Form (ComplexState A t Bool)} {D : Dial SUPlane}

omit [Digit] in
lemma track_bill (c : Tile ℍ) (D : Dial SUPlane) {z} (hz : z ∈ c.source) :
    D.bill (suCoord (track c z 1)) (suCoord (track c z Complex.I)) =
      suProbe D / 4 * QuotientMetricDescent.rate (k := .hyp) c z ^ 2 := by
  let L := suCoord.comp Boom.pull
  change D.bill (L (1 * deriv _ _)) (L (Complex.I * deriv _ _)) = _
  rw [one_mul, D.bill_complex, (R.eye_deriv c hz).2, suProbe, ← l_lift, ← l_lift]
  change _ = D.bill (L 1) (L Complex.I) / 4 * _
  ring

lemma even_pair [Cabin] (h : Arc a b) (hB : Appraisal B) (M : SpecialUnitaryOrbit (pair a b) B D) :
    SymmetricFieldCost (k := .hyp) B (pairDisk a b) (suProbe D / 4) := by
  have h0 (c : Tile ℍ) := M.test c.open_source (pairDisk a b ∘ c) (track c) (by
    intro z hz
    let g := glide c z
    refine ⟨StateSpace.wire (wireRot g), Boom.boost ∘ eye c z,
      StateSpace.isometry_wire (R.vet_wire _), hB.action (R.vet_wire _),
      by rw [Function.comp_apply, R.eye_center, Boom.boost_zero], ?_, ?_⟩
    · exact HasStrictFDerivAt.comp z (f := eye c z) (by rw [R.eye_center]; exact Boom.boost_deriv)
        ((R.eye_deriv c hz).1.hasStrictDerivAt.hasStrictFDerivAt.restrictScalars ℝ)
    · have cts := (R.eye_deriv c hz).1.continuousAt.tendsto
      rw [R.eye_center] at cts
      filter_upwards [cts.eventually Boom.good] with w hw
      refine ⟨hw.1,?_⟩
      rw [Function.comp_apply, ← R.pair_smul h.1 h.2.1]
      exact R.projection h.1 h.2.1 hw.1 hw.2)
  refine ⟨fun c => (h0 c).1, div_nonneg (D.positive _ _) (by norm_num), fun c => ?_⟩
  filter_upwards [(h0 c).2, ae_restrict_mem c.open_source.measurableSet] with z hz hzs
  exact hz.cost.trans (R.track_bill c _ hzs)

variable {p : ℍ → S} {g : ConformalMetric S}
  {ρ : deck p → Matrix (Bool × Bool) (Bool × Bool) ℤ}

section
variable [StateLaws] [Keel]

lemma house_pair (hp : Fleet .hyp p) (hg : Fits .hyp p g)
    (h : Arc a b) (hρ : IsIntegralRep ρ)
    (ha : ∀ d : deck p, ∃ γ : Sl, (∀ z, d.val z = γ • z) ∧ (ρ d).map Int.cast = labelRot γ) :
    StateSpace.House g ρ (pairDisk a b) := by
  obtain ⟨C,hc⟩ := h.2.2
  refine ⟨hρ,fun d z => ?_,span_lip hp.toModel hg (R.pair_bound (R.bound h.1 h.2.1 hc))⟩
  obtain ⟨γ,step,e⟩ := ha d
  rw [step,e,R.pair_smul h.1 h.2.1,R.label]

lemma house_disk (hp : Fleet .hyp p) (hg : Fits .hyp p g)
    (h : Arc a b) (hρ : IsIntegralRep ρ)
    (ha : ∀ d : deck p, ∃ γ : Sl, (∀ z, d.val z = γ • z) ∧ (ρ d).map Int.cast = scene Bool γ) :
    StateSpace.House g ρ (disk a b) := by
  obtain ⟨C,hc⟩ := h.2.2
  refine ⟨hρ,fun d z => ?_,span_lip hp.toModel hg (R.bound h.1 h.2.1 hc).2⟩
  obtain ⟨γ,step,e⟩ := ha d
  rw [step,e,R.disk_smul h.1 h.2.1]

end

variable [MeasurableSpace S] [BorelSpace S] [Cabin] [Keel] [MeshCosts.Scale.{1,1}]

lemma wages (hp : Fleet .hyp p) (hg : Fits .hyp p g) (h : Arc a b)
    (hB : Appraisal B) (M : SpecialUnitaryOrbit (pair a b) B D) :
    B.J p (pairDisk a b) = g.area.real univ * suProbe D / 4 ∧
    B.J p (disk a b) = g.area.real univ * suProbe D / 4 := by
  have E := R.even_pair h hB M
  have e : B.bill p (disk a b) = B.bill p (pairDisk a b) :=
    MeshCosts.bill_post (StateSpace.isometry_act R.toF_det) (hB.symmetry _ R.toF_det) p E.lip
  simp only [Form.J,e,and_self]
  exact (E.fee hp.toModel hg).trans (by ring)

lemma fees [A.Spry] (hp : Fleet .hyp p) (hg : Fits .hyp p g)
    {P : PairGauge} (hP : Matches P) :
    DiskCostLaws (A := A) (t := t) (p := p) g P where
  pair_fee h _ hρ ha := by
    obtain ⟨D,M⟩ := tuneSU tariff h.2.2
    rw [match_H hP h tariff (M.asFormula tariff).bill]
    exact ⟨R.house_pair hp hg h hρ ha, (R.wages hp hg h tariff M).1⟩
  disk_fee h _ hρ ha := by
    obtain ⟨D,M⟩ := tuneSU tariff h.2.2
    rw [match_H hP h tariff (M.asFormula tariff).bill]
    exact ⟨R.house_disk hp hg h hρ ha, (R.wages hp hg h tariff M).2⟩

end Rotation

theorem Mission.of_prerequisites [Cabin] [Keel] [MeshCosts.Scale.{1,1}] (R : Rotation) : Mission where
  rotation := R
  facts := R.facts
  fees hp _ hg _ hP := R.fees hp hg hP

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
