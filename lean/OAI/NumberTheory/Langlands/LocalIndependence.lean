module

public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.LocalLaws
import OAI.NumberTheory.Langlands.MotionArc.MackeyFinite
import OAI.NumberTheory.Langlands.MackeyWeil
import OAI.NumberTheory.Langlands.Square
import OAI.NumberTheory.Langlands.Inflate

/-!
# Localization of parameters and independence of choices
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [FullLocalLaws K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (X : Param (ZF K ι))

section Restrict

variable {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  (a : MotionArc K ι ι')

theorem Param.restrict_locFin {v : FinPlace F} (P : Prolong K ι v)
    {w : FinPlace E} (Q : Prolong K ι' w)
    (b : LocalArc P Q) (h : b.a.f.base = a.f.base) :
    (X.comp a.map).comp Q.locFin =
      (X.comp P.locFin).comp b.mapFin := by
  obtain ⟨z,hz⟩ := a.restrict_locFin P Q b h
  ext x
  rw [char_comp,char_comp,char_comp,char_comp, eq_mul_inv_iff_mul_eq.mpr (hz x), char_conj]

theorem Param.restrict_locInf {v : InfinitePlace F} (P : Prolong K ι v)
    {w : InfinitePlace E} (Q : Prolong K ι' w)
    (b : LocalArc P Q) (h : b.a.f.base = a.f.base) :
    (X.comp a.map).comp Q.locInf =
      (X.comp P.locInf).comp (LocalWeil.map b.g b.continuous) := by
  obtain ⟨z,hz⟩ := a.restrict_locInf P Q b h
  ext x
  rw [char_comp,char_comp,char_comp,char_comp, eq_mul_inv_iff_mul_eq.mpr (hz x), char_conj]

end Restrict


private lemma map_id {L : Type} [NontriviallyNormedField L] [LocalFld L]
    {g : ClosureHom L L} (h : g = .id _) (hc : Continuous g.base) :
    LocalWeil.map g hc = .id _ := by
  subst g; ext; exact LocalWeil.map_id_apply _

namespace Param

section Arch
variable {v : InfinitePlace F} (P Q : Prolong K ι v)

theorem comp_locInf : X.comp P.locInf = X.comp Q.locInf := by
  obtain ⟨b,h,g⟩ := LocalArc.exists_base P Q (.id _) (.id _) continuous_id (fun _ => rfl)
  have e := X.restrict_locInf (MotionArc.id K ι) P Q b h
  rw [MotionArc.id_map, comp_id, map_id g, comp_id] at e
  exact e.symm

theorem fullEuler_arch_eq :
    X.fullEuler.arch v = (X.comp P.locInf).shifts := by
  rw [fullEuler_arch, X.comp_locInf _ P]

end Arch

open UpperRam

variable {v : FinPlace F} (P Q : Prolong K ι v)

theorem comp_locFin_laws :
    (X.comp P.locFin).eulerRoots = (X.comp Q.locFin).eulerRoots ∧
      (X.comp P.locFin).artin = (X.comp Q.locFin).artin := by
  obtain ⟨b,h,g⟩ := LocalArc.exists_base P Q (.id _) (.id _) continuous_id (fun _ => rfl)
  have hs : Function.Surjective b.mapW := by
    intro x
    change x ∈ b.mapW.toMonoidHom.range
    rw [b.range_mapW, map_id g]
    exact ⟨_,rfl⟩
  have hr (r) : (ram r).map b.mapW.toMonoidHom = ram r := by
    have e := b.extension_mapW.comap_ram r
    rw [Ram.psi_self] at e
    rw [← e, Subgroup.map_comap_eq_self_of_surjective hs]
  have e := X.restrict_locFin (MotionArc.id K ι) P Q b h
  rw [MotionArc.id_map, comp_id] at e
  rw [e]
  exact ⟨(eulerRoots_comp_of_surjective _ _ b.compatible_mapW hs).symm,
    (artin_comp_of_surjective _ _ b.compatible_mapW hs hr).symm⟩

theorem fullEuler_roots_eq :
    X.fullEuler.roots v = (X.comp P.locFin).eulerRoots :=
  (X.comp_locFin_laws (.std ..) P).1

theorem fullFamily_artin_eq :
    (X.fullFamily.finite v).artin = (X.comp P.locFin).artin :=
  (X.comp_locFin_laws (.std ..) P).2

end OAI.NumberTheory.Langlands.Param
