module

public import OAI.NumberTheory.Langlands.PlacePt.PointRational
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Orbit topology on place points -/

public section

namespace OAI.NumberTheory.Langlands.PlacePt

open Set Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

instance : WeaklyLocallyCompactSpace (PlacePt K) :=
  ⟨fun x => ⟨_, isCompact_placeFiber K (.id ℚ) x.rational,
    (isOpen_placeFiber ..).mem_nhds (show x ∈ _ from rfl)⟩⟩

private lemma orbit (x : PlacePt K) :
    MulAction.orbit (TimeGroup K) x = placeFiber K (.id ℚ) x.rational :=
  Set.ext fun y => (x.rational_eq y).symm.trans eq_comm

private lemma orbit_open (x : PlacePt K) :
    IsOpenMap fun z : TimeGroup K => z • (⟨x, 1, by simp⟩ : MulAction.orbit (TimeGroup K) x) := by
  have : CompactSpace (MulAction.orbit (TimeGroup K) x) := by
    rw [orbit]
    exact isCompact_iff_compactSpace.mp (isCompact_placeFiber ..)
  have : ContinuousSMul (TimeGroup K) (MulAction.orbit (TimeGroup K) x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  exact isOpenMap_smul_of_sigmaCompact (X := MulAction.orbit (TimeGroup K) x) _

/-- Open orbit map. -/
lemma isOpenMap_orbit (x : PlacePt K) :
    IsOpenMap fun z : TimeGroup K => z • x :=
  have ho : IsOpen (MulAction.orbit (TimeGroup K) x) := by
    rw [orbit]; exact isOpen_placeFiber ..
  ho.isOpenMap_subtype_val.comp (orbit_open x)

instance [SecondCountableTopology K] : SecondCountableTopology (PlacePt K) := by
  let (p : Place ℚ) : SecondCountableTopology (placeFiber K (.id ℚ) p) := by
    obtain ⟨x,rfl⟩ := place_surjective K (.id ℚ) p
    change SecondCountableTopology (placeFiber K (.id ℚ) x.rational)
    rw [← orbit]
    refine IsOpenQuotientMap.secondCountableTopology ⟨?_, ?_, orbit_open x⟩
    · rintro ⟨y,z,hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · exact (continuous_id.smul continuous_const).subtype_mk _
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (isOpen_placeFiber K (.id ℚ))
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x.rational,rfl⟩

end OAI.NumberTheory.Langlands.PlacePt
