module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.HodgeFlag
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.NullDirections
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Interpolation.SplitCost
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.HalfPlane
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Reindex
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory Set SurfaceEnergy SurfaceMetric
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS SchwarzBounds
open scoped Topology UpperHalfPlane Matrix.Norms.Frobenius Cabin

/-! ## Comparison in one tile -/

section
variable {k : Kind}

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
variable [ChartedSpace ℂ S] [IsSurface S] {X : Type*} [MetricSpace X]

-- Adapted from SurfaceMetric.Tint mono (and cf SurfaceMetric.CircuitCosts smul)
lemma fee_upper [Keel] [CompatibleLocalPrices] {p : k.Plane → S} {g : ConformalMetric S} {G : ConformalMetric k.Plane}
    (hp : Fleet k p) (hg : Fits k p g) (hG : Fits k id G)
    {B : Form X} {y : k.Plane → X} (hb : HasPaste B.cost p y (B.bill p y))
    {A : ℝ} (ha : 0 ≤ A)
    {c : Tile k.Plane} (hc : c.target = univ)
    (h : ∀ᵐ z ∂volume.restrict c.source, B.cost (y ∘ c) z ≤ A * G.stretch c z ^ 2) :
    B.J p y ≤ A * g.area.real univ := by
  have he := hp.cover.isLocalHomeomorph
  have ta := (Keel.pull hg hG).tints_area hp.hol he
  have := CompatibleLocalPrices.finite hp hg
  have le : B.bill p y ≤ ENNReal.ofReal A • g.area := by
    apply measure_le_patches (X := ℂ)
    intro x
    obtain ⟨w,rfl⟩ := hp.surj x
    have hw : w ∈ c.target := hc.symm ▸ trivial
    obtain ⟨i,rfl,hz⟩ := Port.at_tile he c (c.map_target hw)
    refine ⟨i.e, ?_, fun s hs hs' => ?_⟩
    · have hy := i.e.map_source hz
      rwa [i.coe, Function.comp_apply, i.c.right_inv hw] at hy
    rw [hb.tints.port i hs hs', Measure.smul_apply, ta.port i hs hs',
      smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hs'.trans i.sub) h] with z he
    rw [ConformalMetric.dye, ← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal he
  have le' := le univ
  rw [Measure.smul_apply, smul_eq_mul] at le'
  simpa only [Form.J, Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) le'

lemma lip_upper {G : ConformalMetric k.Plane} (hG : Fits k id G)
    {y : k.Plane → X} {L : ℝ} (hL : 0 ≤ L)
    {c : Tile k.Plane} (hc : c.target = univ)
    (h : ∀ z ∈ c.source, Pitch (y ∘ c) z (L * G.stretch c z)) :
    LipschitzWith L.toNNReal y := by
  have := QuotientMetricDescent.connected k
  have hy (w) : G.LipAt y w L := by
    have hw : w ∈ c.target := hc.symm ▸ trivial
    rw [← c.right_inv hw, G.lipAt_iff _ (c.map_target hw)]
    exact h _ (c.map_target hw)
  apply LipschitzWith.of_dist_le_mul
  simpa only [QuotientMetricDescent.d_eq hG, Real.coe_toNNReal _ hL] using ConformalMetric.lipschitz_iff.mp hy

end

section

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
  {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} {p : ℍ → S} {ρ : deck p → Matrix n n ℤ}
  {B : Pairing n} {F : ℂ → Filtration n}
  {P : PairGauge} {W : ℤ → ComplexState A t Unit}
  {b h C : ℝ}

omit [Digit] in
lemma PeriodFamily.regular (hf : PeriodFamily ρ B F) {z : ℂ} (hz : 0 < z.im) :
    Regular B F z :=
  (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)).mono
    fun w hw => ⟨hf.positive w hw,hf.horizontal w hw⟩

variable [Schwarz]

omit [A.FlagInterpolation] [A.Fold] [A.Spry] in
lemma PeriodFamily.flex (hf : PeriodFamily ρ B F) (hw : Rated P W B F b h)
    (hn : SchwarzBounds.Bound n C) {z : ℂ} (hz : 0 < z.im)
    {q g} (ho : Ortho B F q g z) :
    Flex P (W ∘ q) (2 * C * z.im⁻¹) h (left (fun w => (g w).val) z) := by
  apply (Schwarz.harmonic (hf.regular hz) ho).toSplit.flex
  · have he := hn.half (fun w h => ⟨hf.positive w h,hf.horizontal w h⟩) hz ho 1
    rw [norm_one,one_div] at he
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
  · intro i j e
    have he := occurs ho.frames.self_of_nhds
    rw [e]
    exact hw.edge ⟨z,hz⟩ _ ((he _).mpr ⟨i,rfl⟩) ((he _).mpr ⟨j,e⟩)

variable [Cabin] [Density]

lemma punctum (hf : PeriodFamily ρ B F) (hP : Matches P) (hw : Rated P W B F b h)
    (hn : SchwarzBounds.Bound n C)
    {s : Set ℂ} (hs : IsOpen s) (hu : ∀ z ∈ s, 0 < z.im)
    {y : ℂ → ComplexState A t n} (hy : ∀ z ∈ s, y z = assign B W (F z))
    (z) (hz : z ∈ s) :
    Pitch y z (b * (2 * (2 * C * z.im⁻¹))) ∧
      ∃ u, IsOpen u ∧ z ∈ u ∧
        ∀ᵐ w ∂volume.restrict u,
          (StateSpace.tariff ..).cost y w ≤ tag n * (h * (2 * C * w.im⁻¹)^2) := by
  obtain ⟨q,g,ho⟩ := Schwarz.gauge (hf.regular (hu _ hz))
  have hb := ho.frames.self_of_nhds
  have hx := hw.speed ⟨z,hu _ hz⟩ _ _ hb
  have hm (i) : (W (q i)).Maxwell := hw.node ⟨z,hu _ hz⟩ _ ((occurs hb _).mpr ⟨i,rfl⟩)
  -- cf SchwarzBounds.Normal Ortho.eventually (tiny inlined).
  have he : ∀ᶠ w in 𝓝 z, w ∈ s ∧ Ortho B F q g w :=
    (hs.eventually_mem hz).and
      ((ho.frames.eventually_nhds.and (ho.smooth.eventually (by decide))).mono fun _ e => ⟨e.1,e.2⟩)
  obtain ⟨u,j,o,hzu⟩ := mem_nhds_iff.mp he
  have l (w) (e : w ∈ u) : y w = (StateSpace.cfamily (W ∘ q)).wire (g w).val :=
    (hy w (j e).1).trans
      (assign_eq (hw.node ⟨w, hu _ (j e).1⟩) ((j e).2.frames.self_of_nhds))
  have f (w) (e : w ∈ u) := hf.flex hw hn (hu _ (j e).1) (j e).2
  have d (w) := vet.mp (g w).isUnit
  have r (w) (e : w ∈ u) := (j e).2.smooth.of_le (show 1 ≤ 2 by decide)
  refine ⟨(f z hzu).pitch hm hx (d z) (r z hzu) ((o.eventually_mem hzu).mono l), u,o,hzu, ?_⟩
  have a := (Density.atA.quotes hP (W ∘ q) hm ⟨_,hx⟩ _ tariff o
    (fun w e => (r w e).contDiffWithinAt) (fun w _ => d w) l).2
  filter_upwards [ae_restrict_mem o.measurableSet, a] with w e he
  exact (f w e).cap he hw.h0

/-! ## Global estimates -/

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S] {g : ConformalMetric S}
  [Keel] [CompatibleLocalPrices] [GridBounds.{1}]

omit [Schwarz] [Density] in
lemma billed (hp : Fleet .hyp p) (hg : Fits .hyp p g)
    (hf : PeriodFamily ρ B F) (hw : Rated P W B F b h)
    {G : ConformalMetric Kind.hyp.Plane} (hG : Fits .hyp id G)
    {c : Tile Kind.hyp.Plane} (hc : c.target = univ)
    {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hL : ∀ z ∈ c.source, Pitch (field B W F ∘ c) z (L * G.stretch c z))
    (hM : ∀ᵐ z ∂volume.restrict c.source,
      (StateSpace.tariff ..).cost (field B W F ∘ c) z ≤ M * G.stretch c z ^ 2) :
    Bill g ρ (field B W F) L M := by
  let y := field B W F
  have a := lip_upper hG hl hc hL
  have e (d : deck p) (z : ℍ) : y (d.val z) = (y z).wire ((ρ d).map Int.cast) := by
    dsimp [y,field]
    rw [hf.equivariant d z]
    apply assignment.reframe (hf.positive _ z.2) (hw.node z) _ (hf.isom d).isUnit (hf.isom d)
    rw [← hf.equivariant d z]
    exact hf.positive _ (d.val z).2
  have coast := Heat.Harbor.coast hp hg
  have house : StateSpace.House g (fun d => twin (ρ d)) y :=
    ⟨twin_rep hf.rep, fun d z => (e d z).trans
      (assignment.context _ ((Matrix.isUnit_iff_isUnit_det _).mp (hf.rep.isUnit d)) _).symm,
      span_lip hp.toModel hg a⟩
  have hb := (GridBounds.solvent coast (StateSpace.House.admissible house)).hasBill
    _ StateSpace.isTariff_tariff.valid.toLocal (StateSpace.monodromy_mapsTo house.mono)
  have energy := fee_upper hp hg hG hb hm hc hM
  refine ⟨house,e,hl,a,energy,fun J => ⟨?_,(StateSpace.House.restrict coast J house).2.trans energy⟩⟩
  simpa only [one_mul] using! (StateSpace.lipschitz_restrict (J.all _)).comp a

lemma one_bill (hp : Fleet .hyp p) (hg : Fits .hyp p g) (hP : Matches P)
    (hf : PeriodFamily ρ B F) (hw : Rated P W B F b h)
    (hn : SchwarzBounds.Bound n C)
    {R : ℝ} (hR : 0 ≤ R) (h1 : 4*C ≤ R) (h2 : tag n * (2*C)^2 ≤ R) :
    Bill g ρ (field B W F) (R*b) (R*h) := by
  obtain ⟨G,hG⟩ := Keel.plane_gown .hyp
  obtain ⟨c,hc,he⟩ := QuotientMetricDescent.tile .hyp
  have key {z} (hz : z ∈ c.source) : Kind.hyp.coord (c z) = z := by
    rw [← he,c.left_inv hz]
  have hu z (hz : z ∈ c.source) : 0 < z.im := by
    rw [← key hz]
    exact (c z).2
  have stretch z (hz : z ∈ c.source) : G.stretch c z = z.im⁻¹ := by
    rw [QuotientMetricDescent.coord_stretch hG he hz]
    change (Kind.hyp.coord (c z)).im⁻¹ = _
    rw [key hz]
  have hy z (hz : z ∈ c.source) : (field B W F ∘ c) z = assign B W (F z) :=
    congrArg (fun ζ => assign B W (F ζ)) (key hz)
  have r := punctum hf hP hw hn c.open_source hu hy
  refine billed hp hg hf hw hG hc (mul_nonneg hR hw.b0) (mul_nonneg hR hw.h0) ?_ ?_
  · intro z hz
    rw [stretch z hz]
    apply (r z hz).1.mono
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hw.b0)
        (inv_nonneg.mpr (hu z hz).le))
  · filter_upwards [MeshCosts.ae_here (fun z hz => (r z hz).2),
      ae_restrict_mem c.open_source.measurableSet] with z hz hz'
    rw [stretch z hz']
    exact hz.trans (le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hw.h0) (sq_nonneg _)))

end

public theorem Variations.of_prerequisites [s : Schwarz] [Cabin] [Density]
    [Keel] [CompatibleLocalPrices] [GridBounds.{1}] : Variations where
  frame := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive
  occurs := Vec.occurs
  assignment := Vec.assignment
  uniform d := by
    obtain ⟨C,hC,hn⟩ := s.rankBound d
    let R := max (4*C) (((d : ℝ)^2 + 1) * (2*C)^2)
    have hR : 0 < R := lt_max_of_lt_left (by positivity)
    refine ⟨R, hR, ?_⟩
    intro _ A _ _ _ t P hP n _ _ hn' S _ _ _ _ _ p g hp hg ρ B F hf W b h hw
    refine one_bill hp hg hP hf hw (hn n hn') hR.le (le_max_left ..)
      (le_trans ?_ (le_max_right ..))
    unfold tag
    gcongr

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
