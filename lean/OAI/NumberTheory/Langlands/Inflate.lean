module

public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.Param.Sp

/-!
# Euler factors under inflation
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W']

namespace WeilDegree.Compatible

variable {f : W →* W'} (hf : Compatible f)
include hf

theorem time_apply (x : W) : HasTime.time (f x) = HasTime.time x := by
  rw [time_eq,time_eq,hf.deg_eq,hf.q_eq,Nat.cast_pow,Real.log_pow]
  push_cast
  ring

theorem map_inertia_of_surjective (hs : Function.Surjective f) :
    (inertia W).map f = inertia W' := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hf.inertia_iff.mpr hx
  · obtain ⟨x,rfl⟩ := hs y
    exact fun h => ⟨x,hf.inertia_iff.mp h,rfl⟩

theorem d_eq_one_of_surjective (hs : Function.Surjective f) : hf.d = 1 := by
  obtain ⟨x,hx⟩ := hs (frob _)
  have e := hf.deg_eq x
  rw [hx,deg_frob] at e
  have hd : (hf.d : ℤ) ∣ 1 := ⟨_,e⟩
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hd)

end WeilDegree.Compatible


namespace Param

section Euler

variable (P : Param (W' × SU2)) (f : W →ₜ* W')
    (hf : Compatible f.toMonoidHom)

include hf

theorem kerPart_comp :
    (P.comp (f.prodMap (.id _))).kerPart = P.kerPart.comp f := by
  induction P using sp_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | sp => simp [kerPart_sp, comp_twist _ _ _ (fun x => hf.time_apply x)]

theorem weilPart_comp :
    (P.comp (f.prodMap (.id _))).weilPart = P.weilPart.comp f := by
  induction P using sp_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | sp => simp [weilPart_sp, comp_twist _ _ _ (fun x => hf.time_apply x)]

variable (hs : Function.Surjective f)
include hs

theorem eulerPart_comp_of_surjective :
    (P.comp (f.prodMap (.id _))).eulerPart = P.eulerPart.comp f := by
  rw [eulerPart, kerPart_comp _ _ hf]
  exact fixed_comp _ _ _ _ (hf.map_inertia_of_surjective hs)

theorem eulerRoots_comp_of_surjective :
    (P.comp (f.prodMap (.id _))).eulerRoots = P.eulerRoots := by
  rw [eulerRoots, eulerPart_comp_of_surjective _ _ hf hs, roots_comp]
  refine (P.eulerRoots_of_frob _ ?_).symm
  exact (hf.deg_eq _).trans (by rw [hf.d_eq_one_of_surjective hs]; simp)

theorem unramified_comp_of_surjective :
    (P.comp (f.prodMap (.id _))).Unramified ↔ P.Unramified := by
  apply trivialOn_comp
  ext ⟨y,u⟩
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨⟨x,v⟩,hx,e⟩
    cases e
    exact ⟨hf.inertia_iff.mpr hx.1,trivial⟩
  · obtain ⟨x,rfl⟩ := hs y
    exact fun h => ⟨(x,u),⟨hf.inertia_iff.mp h.1,trivial⟩,rfl⟩

end Euler

open UpperRam

variable [UpperRam W] [UpperRam W']

theorem swan_comp_of_map_ram (P : Param W') (f : W →ₜ* W')
    (hr : ∀ r, (ram r).map f.toMonoidHom = ram r) :
    (P.comp f).swan = P.swan := by
  unfold swan FRep.swan
  congr 1
  funext r
  change ((P.comp f).dim : ℝ) - (P.comp f).fixedDim (ram r) =
    P.dim - (P.fixedDim (ram r) : ℝ)
  rw [dim_comp, fixedDim_comp _ _ _ _ (hr r)]

theorem artin_comp_of_surjective (P : Param (W' × SU2)) (f : W →ₜ* W')
    (hf : Compatible f.toMonoidHom) (hs : Function.Surjective f)
    (hr : ∀ r, (ram r).map f.toMonoidHom = ram r) :
    (P.comp (f.prodMap (.id _))).artin = P.artin := by
  rw [artin, eulerPart_comp_of_surjective _ _ hf hs, weilPart_comp _ _ hf,
      dim_comp, dim_comp, swan_comp_of_map_ram _ _ hr]
  rfl

end Param
end OAI.NumberTheory.Langlands
