module

public import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
public import OAI.NumberTheory.Langlands.Period.Canonical.InterpolationClosure
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.ArithmeticGeometry.Langlands.Monodromy.MonodromyAPI
import OAI.NumberTheory.Langlands.MonodromyTransfer
import OAI.ArithmeticGeometry.Langlands.PeriodRR.MonodromyCore
import OAI.ArithmeticGeometry.Langlands.Lang.Conclusion
import OAI.ArithmeticGeometry.Langlands.Sen.InertiaClosure
import OAI.NumberTheory.Langlands.RamificationClosure
import OAI.NumberTheory.Langlands.Period.Canonical.SemistableExtensionClosure

/-!
# Period monodromy: closure

Combine Sen's criterion with the unramified frames. Apply the monodromy
theorem of PeriodRR and the transfer result.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period

open ArithmeticGeometry.Langlands

open PeriodRR Filter Topology Function

section
variable [PeriodRings] [PeriodRingModel] [Sen.InertiaAPI] [UnramifiedPeriods]

private theorem criterion
    : CriterionWitness := by
  constructor
  intro p _ G _ _ _ _ π hc hi ho i _ _ ρ B hu hB
  let e : G ≃* π.range := MonoidHom.ofInjective hi
  have he (g : π.range) : π (e.symm g) = g :=
    congrArg Subtype.val (e.apply_symm_apply g)
  let r := ρ.comp e.symm.toMonoidHom
  obtain ⟨hr, -, hu'⟩ := Sen.InertiaAPI.criterion ho r hu fun g => by
    have := hB (e.symm g)
    rw [he] at this; exact this
  obtain ⟨s, hs, hs'⟩ := (mem_nhds_subtype _ _ _).mp hu'
  obtain ⟨L, hL, hL'⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp
    (inter_mem hs (ho.mem_nhds π.range.one_mem))
  have hle : L.fixingSubgroup ≤ π.range := fun _ hg => (hL' hg).2
  have ho' := L.fixingSubgroup_isOpen
  obtain ⟨P, hP, hP'⟩ := UnramifiedPeriods.exists_matrix ho'
    (r.comp (Subgroup.inclusion hle))
    (hr.comp (continuous_subtype_val.subtype_mk _))
    (fun g => hs' (a := Subgroup.inclusion hle g) (hL' g.prop).1)
  let f := algebraMap (BCris p) (BSt p)
  refine ⟨P.map f, hP.map f.mapMatrix, ?_⟩
  have ht : Tendsto π (𝓝 1) (𝓝 1) := by simpa only [map_one] using hc.tendsto 1
  filter_upwards [ht (ho'.mem_nhds L.fixingSubgroup.one_mem)] with g hg
  have hp := hP' ⟨π g, hg⟩
  change (ρ (e.symm (e g))).map _ * P.map (fun x => π g • x) = P at hp
  rw [e.symm_apply_apply] at hp
  have h1 : ((ρ g).map (algebraMap _ (BCris p))).map f =
      (ρ g).map (algebraMap _ (BSt p)) :=
    Matrix.ext fun j k => (IsScalarTower.algebraMap_apply _ _ _ (ρ g j k)).symm
  have h2 : (P.map (fun x => π g • x)).map f = (P.map f).map (fun x => π g • x) :=
    Matrix.ext fun j k => (BSt.smul_cris _ (P j k)).symm
  rw [← h1, ← h2, ← Matrix.map_mul, hp]

end

private theorem transfer
    [PeriodRings] [Monodromy] : PeriodMonodromy :=
  PeriodMonodromy.transfer fun _ _ H ho X hx => by
    have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
    exact Monodromy.pot_st H.subtype continuous_subtype_val Subtype.val_injective
      (by rw [Subgroup.range_subtype]; exact ho) X hx

namespace Canonical

open scoped FF.Canonical

public scoped instance inertiaAPI : Sen.InertiaAPI := by
  have := localRamificationLaw
  exact Sen.inertiaAPI

public scoped instance monodromy : Monodromy := by
  have := Lang.hasModels
  have := Lang.unramifiedPeriods
  have := criterion
  exact proveMonodromy

public scoped instance periodMonodromy : PeriodMonodromy := by
  exact transfer

end Canonical

end OAI.NumberTheory.Langlands.Period
