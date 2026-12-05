module

public import OAI.Yamabe.TorusCap.Boundary.CollarResidualLieRestriction
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeOutputJets
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.Manifolds.Tube.Domains

namespace OAI

/-!
# Gluing gauges

Gauges are, via positive-spinor action, Sobolev sections of
an associated endomorphism bundle. Their image is characterized
pointwise, compatibly with the restrictions. Thus to glue them
it suffices to glue the matrix sections.
-/

set_option autoImplicit false

public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Manifolds Sobolev OAI.Yamabe.Boundary Monopole Gauge

/-- Conjugation preserves the property of coming from the gauge group. -/
private theorem pos_back (k : SpinGaugeGroup) {a : Spinor →L[ℝ] Spinor} {z : SpinGaugeGroup}
    (hz : SpinGaugeGroup.rot z = 1) (e : box k a = (SpinGaugeGroup.pos z : Spinor →L[ℝ] Spinor)) :
    ∃ z' : SpinGaugeGroup, SpinGaugeGroup.rot z' = 1 ∧ (SpinGaugeGroup.pos z' : Spinor →L[ℝ] Spinor) = a := by
  refine ⟨k⁻¹ * z * k, ?_, ?_⟩
  · rw [map_mul, map_mul, hz, mul_one, map_inv, inv_mul_cancel]
  · apply (box k).injective
    rw [box_pos, e, show k * (k⁻¹ * z * k) * k⁻¹ = z by simp [mul_assoc]]

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
venues L EL
include EL
variable [CompactSpace L] [DimensionLEFour EL]
venues R ER
include ER
variable [CompactSpace R] [DimensionLEFour ER]

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X} {m : ℕ} [HighOrder m]
variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]
variable (hg : g.Regular) (hb : b.Compatible g)
include hg hb

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
private theorem matrix_split (x : SobolevGaugeGroup b.whole.bundle m) :
    Prod.map SobolevGaugeGroup.matrix SobolevGaugeGroup.matrix (gaugeSplitting g b m x) =
    (b.push box).splitSobolev g m x.matrix := by
  refine Prod.ext (HilbertSections.val_injective ?_) (HilbertSections.val_injective ?_)
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_fst hg (hb.push box) x.matrix).symm
    funext a
    change (SpinGaugeGroup.pos ((leftRestriction g b).pullbackGauge m x a) : Spinor →L[ℝ] Spinor) = _
    rw [(ok_leftRestriction hg hb).pullbackGauge_val]
    exact (box_pos _ _).symm
  · refine Eq.trans ?_ (BundleGluing.splitSobolev_snd hg (hb.push box) x.matrix).symm
    funext a
    change (SpinGaugeGroup.pos ((rightRestriction g b).pullbackGauge m x a) : Spinor →L[ℝ] Spinor) = _
    rw [(ok_rightRestriction hg hb).pullbackGauge_val]
    exact (box_pos _ _).symm

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
theorem gaugeSplitting_injective : Function.Injective (gaugeSplitting g b m) := by
  intro x y h
  apply SobolevGaugeGroup.matrix_injective
  apply BundleGluing.splitSobolev_injective hg (hb.push box)
  exact (matrix_split hg hb x).symm.trans
    ((congrArg (Prod.map SobolevGaugeGroup.matrix SobolevGaugeGroup.matrix) h).trans (matrix_split hg hb y))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)] in
private theorem exists_gauge
    {x : SobolevGaugeGroup b.left.bundle m × SobolevGaugeGroup b.right.bundle m}
    {a : (b.whole.push box).bundle.SobolevSections m}
    (e : (b.push box).splitSobolev g m a = Prod.map SobolevGaugeGroup.matrix SobolevGaugeGroup.matrix x) :
    ∃ y : SobolevGaugeGroup b.whole.bundle m, y.matrix = a := by
  have h (p : X) : ∃ z : SpinGaugeGroup, SpinGaugeGroup.rot z = 1 ∧ (SpinGaugeGroup.pos z : Spinor →L[ℝ] Spinor) = a p := by
    rcases g.cases p with ⟨l, rfl⟩ | ⟨r, rfl⟩
    · have h := BundleGluing.splitSobolev_fst hg (hb.push box) a
      rw [e] at h
      exact pos_back (b.identifyLeft l) (x.1.rot l) (congrFun h l).symm
    · have h := BundleGluing.splitSobolev_snd hg (hb.push box) a
      rw [e] at h
      exact pos_back (b.identifyRight r) (x.2.rot r) (congrFun h r).symm
  choose y hy he using h
  have heq := funext he
  have hs : (b.whole.bundle.positiveSpinors.hom b.whole.bundle.positiveSpinors).SobolevSection m
      (fun p => (SpinGaugeGroup.pos (y p) : Spinor →L[ℝ] Spinor)) := by
    rw [heq]
    exact a.property
  exact ⟨⟨y, hy, hs⟩, HilbertSections.val_injective heq⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace R]
    [BorelSpace R] in
theorem mem_range_gaugeSplitting_iff
    (x : SobolevGaugeGroup b.left.bundle m × SobolevGaugeGroup b.right.bundle m) :
    x ∈ Set.range (gaugeSplitting g b m) ↔
      ∀ i < m, gaugeJets g.leftTube b.left m i x.1 = gaugeJets g.rightTube b.right m i x.2 := by
  have main : x ∈ Set.range (gaugeSplitting g b m) ↔
      Prod.map SobolevGaugeGroup.matrix SobolevGaugeGroup.matrix x ∈ ((b.push box).splitSobolev g m).range := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.matrix, (matrix_split hg hb y).symm⟩
    · rintro ⟨a, e⟩
      obtain ⟨y, rfl⟩ := exists_gauge hg hb e
      use y
      have h := (matrix_split hg hb y).trans e
      exact Prod.ext
        (SobolevGaugeGroup.matrix_injective _ _ (congrArg Prod.fst h))
        (SobolevGaugeGroup.matrix_injective _ _ (congrArg Prod.snd h))
  refine (main.trans (BundleGluing.mem_range_splitSobolev_iff hg (hb.push box) _)).trans ?_
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [gaugeJets_eq hg.regular_leftTube hb.left hi, gaugeJets_eq hg.regular_rightTube hb.right hi]
  rfl

/-! ### Raw restriction -/

omit [Fact (b.right.bundle.Regular ⊤)] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] in
theorem gaugeLocal_pullGG_left (u : SobolevGaugeGroup b.whole.bundle m) :
    Set.EqOn (gaugeLocal g.leftTube b.left ((leftRestriction g b).pullbackGauge m u)) (gaugeLocal g.tube b.whole u) g.leftTube.domain := by
  rw [(ok_leftRestriction hg hb).pullbackGauge_val]
  intro p hp
  let k := b.identifyLeft (g.leftTube p)
  change (b.left.frame p)⁻¹ * (k * u (g.left (g.leftTube p)) * k⁻¹) * b.left.frame p =
    (b.whole.frame p)⁻¹ * u (g.tube p) * b.whole.frame p
  rw [g.left_emb hp, ← hb.left_frame p hp]
  simp [k, mul_assoc]

omit [Fact (b.right.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L] [BorelSpace
    L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER]
    [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] ER in
theorem gaugePointwiseTrace_pullGG_left (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugePointwiseTrace g.leftTube b.left ((leftRestriction g b).pullbackGauge m u) = gaugePointwiseTrace g.tube b.whole u :=
  funext fun y => gaugeLocal_pullGG_left hg hb u (g.leftTube.centralSlice_domain y)

omit [Fact (b.left.bundle.Regular ⊤)] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] in
theorem gaugeLocal_pullGG_right (u : SobolevGaugeGroup b.whole.bundle m) :
    Set.EqOn (gaugeLocal g.rightTube b.right ((rightRestriction g b).pullbackGauge m u)) (gaugeLocal g.tube b.whole u) g.rightTube.domain := by
  rw [(ok_rightRestriction hg hb).pullbackGauge_val]
  intro p hp
  let k := b.identifyRight (g.rightTube p)
  change (b.right.frame p)⁻¹ * (k * u (g.right (g.rightTube p)) * k⁻¹) * b.right.frame p =
    (b.whole.frame p)⁻¹ * u (g.tube p) * b.whole.frame p
  rw [g.right_emb hp, ← hb.right_frame p hp]
  simp [k, mul_assoc]

omit [Fact (b.left.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] EL in
theorem gaugePointwiseTrace_pullGG_right (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugePointwiseTrace g.rightTube b.right ((rightRestriction g b).pullbackGauge m u) = gaugePointwiseTrace g.tube b.whole u :=
  funext fun y => gaugeLocal_pullGG_right hg hb u (g.rightTube.centralSlice_domain y)

end Yamabe.TorusCap.Boundary.Collar

end

end

end OAI
