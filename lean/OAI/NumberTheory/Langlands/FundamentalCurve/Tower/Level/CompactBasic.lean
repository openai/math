module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Group.Defs
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Compact orbit topology and law
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Topology Set _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} [L.CompactLaws]

namespace CompactPt

theorem isOpen_orbit (x : L.CompactPt) : IsOpen (MulAction.orbit L.Z x) := by
  have h : MulAction.orbit L.Z x = pt ⁻¹' (MulAction.orbit L.Z x.pt) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z,rfl⟩
    · rintro ⟨z,h⟩; exact ⟨z,pt_injective h⟩
  rw [h]
  exact (L.open_ptOrbit _).preimage continuous_pt

theorem isOpenEmbedding_pt : IsOpenEmbedding (pt (L := L)) where
  toIsEmbedding := isEmbedding_pt
  isOpen_range := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨x,rfl⟩
    apply Filter.mem_of_superset ((L.open_ptOrbit _).mem_nhds (MulAction.mem_orbit_self ..))
    rintro _ ⟨z,rfl⟩
    exact ⟨z • x,rfl⟩)

theorem isOpenEmbedding_point : IsOpenEmbedding (point (L := L)) :=
  WireSys.SubRightAct.Pt.embedding.comp isOpenEmbedding_pt

instance : WeaklyLocallyCompactSpace L.CompactPt :=
  ⟨fun x => ⟨_, x.isCompact_orbit, x.isOpen_orbit.mem_nhds (MulAction.mem_orbit_self ..)⟩⟩

@[simp] theorem label_smul (x : L.CompactPt) (z : L.Z) :
    (z • x).label = x.label := by
  symm; exact (x.label_eq _).mpr ⟨z,rfl⟩

theorem orbit_eq (x : L.CompactPt) :
    MulAction.orbit L.Z x = {y | y.label = x.label} :=
  Set.ext fun y => (x.label_eq y).symm.trans eq_comm

theorem isLocallyConstant_label : IsLocallyConstant (label (L := L)) := by
  exact (IsLocallyConstant.iff_exists_open ..).mpr fun x =>
    ⟨_, x.isOpen_orbit, MulAction.mem_orbit_self ..,
      fun _ hy => ((x.label_eq _).mpr hy).symm⟩

theorem label_surjective : Function.Surjective (label (L := L)) :=
  fun v => ⟨L.compactPt v (Classical.ofNonempty), label_compactPt ..⟩

omit [L.CompactLaws] in
private theorem orbit_open (x : L.CompactPt) : IsOpenMap fun z : L.Z =>
    z • (⟨x, MulAction.mem_orbit_self ..⟩ : MulAction.orbit L.Z x) := by
  have := isCompact_iff_compactSpace.mp x.isCompact_orbit
  have : ContinuousSMul L.Z (MulAction.orbit L.Z x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  exact isOpenMap_smul_of_sigmaCompact (X := MulAction.orbit L.Z x) _

theorem isOpenMap_orbit (x : L.CompactPt) : IsOpenMap fun z : L.Z => z • x :=
  x.isOpen_orbit.isOpenMap_subtype_val.comp (orbit_open x)

theorem isOpen_label (v) : IsOpen {x : L.CompactPt | x.label = v} := by
  obtain ⟨x,rfl⟩ := label_surjective (L := L) v
  rw [← orbit_eq]
  exact x.isOpen_orbit

theorem isCompact_label (v) : IsCompact {x : L.CompactPt | x.label = v} := by
  obtain ⟨x,rfl⟩ := label_surjective (L := L) v
  rw [← orbit_eq]
  exact x.isCompact_orbit

-- Like PlacePt.PointTopology.
instance [SecondCountableTopology L.K] : SecondCountableTopology L.CompactPt := by
  let (v : Option Nat.Primes) : SecondCountableTopology {x : L.CompactPt | x.label = v} := by
    obtain ⟨x,rfl⟩ := label_surjective (L := L) v
    rw [← orbit_eq]
    refine IsOpenQuotientMap.secondCountableTopology ⟨?_, ?_, orbit_open x⟩
    · rintro ⟨y,z,hz⟩; exact ⟨z, Subtype.ext hz⟩
    · exact (continuous_id.smul continuous_const).subtype_mk _
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (isOpen_label (L := L))
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_, rfl⟩

theorem tangent_eval (x : L.CompactPt) : L.tangent x.eval = x.point :=
  (point_compactPt ..).symm.trans (congrArg _ x.compactPt_eval)

end CompactPt

variable (L) (v : Option Nat.Primes)

theorem range_compactPt : range (L.compactPt v) = {x | x.label = v} := by
  ext x
  exact ⟨by rintro ⟨_, rfl⟩; exact label_compactPt .., by
    rintro (rfl : x.label = v)
    exact ⟨_, x.compactPt_eval⟩⟩

instance : IsProbabilityMeasure (L.compactLaw v) := by
  rw [compactLaw_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff
    (L.continuous_compactPt v).aemeasurable).mpr inferInstance


instance : (L.compactLaw v).Regular := by
  rw [compactLaw_eq_map]
  have := Measure.InnerRegular.map_of_continuous (μ := (B.compact v).law) (L.continuous_compactPt v)
  infer_instance

theorem ae_compactLaw : ∀ᵐ x ∂(L.compactLaw v), x.label = v := by
  rw [compactLaw_eq_map, ae_map_iff (L.continuous_compactPt v).aemeasurable
    (CompactPt.isOpen_label _).measurableSet]
  exact .of_forall fun _ => label_compactPt ..

instance : SMulInvariantMeasure L.Z L.CompactPt (L.compactLaw v) where
  measure_preimage_smul z _ h := by
    rw [← Measure.map_apply _ h, map_compactLaw_smul]
    apply Continuous.measurable
    fun_prop

theorem support_compactLaw : (L.compactLaw v).support = {x | x.label = v} := by
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hv
    exact (h _ ((CompactPt.isCompact_label v).isClosed.isOpen_compl.mem_nhds hv)).ne'
      (L.ae_compactLaw v)
  · intro hx U hU
    rw [← L.range_compactPt v] at hx
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨V,hV,ho,ha⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hV)
    rw [compactLaw_eq_map, Measure.map_apply (L.continuous_compactPt v).measurable ho.measurableSet]
    exact (ho.preimage (L.continuous_compactPt v)).measure_pos _ ⟨a,ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
