module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.BettiMarking
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Holomorphic disks in an étale coordinate

A disk in one fiber fixes the coefficients of the étale coordinate and varies
its polynomial variable. The resulting map to the analytification is an
embedding with open image in that fiber.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open AlgebraicGeometry TopologicalSpace Topology
open PeriodRelations.Adelic.Relative.GenericFiber

variable {A : Type} [CommRing A]

/-- A holomorphic disk varying in an étale coordinate. -/
structure EtaleCoordinateDisk (a : Axis A) (U : Opens ℂ) where
  eval : U → A →+* ℂ
  κ : a.B →+* ℂ
  base (z : U) : (eval z).comp a.const = κ
  coord (z : U) : eval z a.t = z.val
  hol : A →+* HolFunc U
  eval_hol (z : U) : (HolFunc.eval z).toRingHom.comp hol = eval z

variable {a : Axis A} {U : Opens ℂ}

theorem EtaleCoordinateDisk.hol_apply (b : EtaleCoordinateDisk a U) (r : A) (z : U) :
    b.hol r z = b.eval z r := DFunLike.congr_fun (b.eval_hol z) r

def EtaleCoordinateDisk.probe (b : EtaleCoordinateDisk a U) : C(U, (Sp A).pt ℂ) :=
  ⟨fun z => Sp.pt (b.eval z), by
    simp_rw [← b.eval_hol]
    exact (QC.diskPt b.hol).continuous⟩

namespace EtaleCoordinateDisk

variable {A : Type} [CommRing A] {a : Axis A} {U : Opens ℂ} (b : EtaleCoordinateDisk a U)

lemma probe_base (z : U) :
    (Sp.map a.const).pt (b.probe z) = Sp.pt b.κ := by
  change (Sp.map _).pt (Sp.pt _) = _
  rw [Sp.map_pt, Sp.toRingHom_pt, b.base]

lemma probe_coordinate (z : U) : (b.probe z).toRingHom a.t = z.val := by
  change (Sp.pt _).toRingHom _ = _
  rw [Sp.toRingHom_pt, b.coord]

lemma isEmbedding_probe : IsEmbedding b.probe := by
  apply IsEmbedding.of_comp b.probe.continuous (Sp.continuous_toRingHom_apply A a.t)
  convert IsEmbedding.subtypeVal using 1
  exact funext b.probe_coordinate

lemma isOpen_preimage_range_probe {T : Type} [TopologicalSpace T]
    (f : T → (Sp A).pt ℂ) (hf : Continuous f)
    (h : ∀ t, (Sp.map a.const).pt (f t) = Sp.pt b.κ) :
    IsOpen (f ⁻¹' Set.range b.probe) := by
  have : Etale (Sp.map a.poly) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr a.ét
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨z, hz⟩
  obtain ⟨O, op, ht, inj⟩ := (Sp.map a.poly).isLocallyInjective_pt (f t)
  have op' := U.isOpen.isOpenMap_subtype_val _ (op.preimage b.probe.continuous)
  refine ⟨_, ?_, (op.preimage hf).inter (op'.preimage
    ((Sp.continuous_toRingHom_apply A a.t).comp hf)),
    ht, z, show b.probe z ∈ O from hz.symm ▸ ht, ?_⟩
  · rintro t' ⟨ht', z', hz', e⟩
    refine ⟨z', inj hz' ht' ?_⟩
    rw [Sp.map_pt, Sp.map_pt]
    congr 1
    refine Polynomial.ringHom_ext (fun c => ?_) ((b.probe_coordinate z').trans e)
    have h' := congrArg Scheme.pt.toRingHom ((b.probe_base z').trans (h t').symm)
    rw [Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at h'
    exact DFunLike.congr_fun h' c
  · change z.val = (f t).toRingHom _
    rw [← hz, b.probe_coordinate]

end EtaleCoordinateDisk

end OAI.NumberTheory.Transcendence.IteratedPeriods
