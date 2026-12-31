module

public import OAI.NumberTheory.Langlands.FractionalIdealOfIdele
public import OAI.NumberTheory.Langlands.RatComp
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Congruence
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Canonical rational idele representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open Langlands

open _root_.NumberField
open scoped Classical

abbrev arch := Rat.infinitePlace

/-- Real component. -/
def signpost : Idele ℚ →ₜ* ℝ where
  toFun x := arch.ratCompEquiv (x arch.toPlace)
  map_one' := map_one _
  map_mul' _ _ := map_mul arch.ratCompEquiv _ _
  continuous_toFun :=
    arch.ratCompEquiv.continuous.comp
      (Units.continuous_val.comp (Idele.eval arch.toPlace).continuous)

theorem signpost_eq (x : Idele ℚ) :
    signpost x = arch.ratCompEquiv (x arch.toPlace) := rfl

theorem signpost_principal (x : ℚˣ) :
    signpost (Idele.principal ℚ x) = ((x : ℚ) : ℝ) := by
  rw [signpost_eq, Idele.principal_apply_val]
  simp

def cap : Subgroup (Idele ℚ) where
  carrier := {x | x ∈ Idele.level ∅ ∧ 0 < signpost x}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, by rw [map_mul]; exact mul_pos hx.2 hy.2⟩
  inv_mem' hx := ⟨inv_mem hx.1, by rw [map_inv]; exact inv_pos.mpr hx.2⟩

theorem mem_cap (x : Idele ℚ) : x ∈ cap ↔
    (∀ v : FinPlace ℚ, ‖(x v.toPlace : v.Comp)‖ = 1) ∧ 0 < signpost x := by
  simp [cap, Idele.mem_level_empty, FinPlace.mem_ringUnits]

theorem principal_cap {x : ℚˣ} (hx : Idele.principal ℚ x ∈ cap) : x = 1 := by
  have int (y : ℚˣ) (hy : Idele.principal ℚ y ∈ cap) : ∃ a : ℤ, (a : ℚ) = y := by
    refine integral fun w => ?_
    rw [← Idele.principal_apply_val]
    exact (((mem_cap _).mp hy).1 w).le
  obtain ⟨a,ha⟩ := int x hx
  obtain ⟨b,hb⟩ := int x⁻¹ (by rw [map_inv]; exact inv_mem hx)
  have hm : a*b = 1 := by
    exact_mod_cast show (a : ℚ) * b = 1 by rw [ha,hb,Units.mul_inv]
  have hp := ((mem_cap _).mp hx).2
  rw [signpost_principal, ← ha] at hp
  rcases Int.isUnit_iff.mp (show IsUnit a from ⟨⟨a,b,hm,(mul_comm ..).trans hm⟩,rfl⟩) with rfl|rfl
  · exact Units.ext (by simp [← ha])
  · norm_num at hp

def capMk : cap →ₜ* IdeleClass ℚ :=
  ⟨(IdeleClass.mk ℚ).toMonoidHom.comp cap.subtype,
   (IdeleClass.mk ℚ).continuous.comp continuous_subtype_val⟩

theorem capMk_bijective : Function.Bijective capMk := by
  constructor
  · rw [injective_iff_map_eq_one _]
    rintro ⟨x,hx⟩ h
    obtain ⟨y,rfl⟩ := (IdeleClass.mk_eq_one x).mp h
    exact Subtype.ext (by change Idele.principal ℚ y = 1; rw [principal_cap hx,map_one])
  · intro c
    have : Subsingleton (ClassGroup (𝓞 ℚ)) := Fintype.card_le_one_iff_subsingleton.mp
      Rat.classNumber_eq.le
    obtain ⟨x,hx,rfl⟩ := IdeleClass.mem_level.mp ((IdeleClass.idealClass_eq_one c).mp
      (Subsingleton.elim _ _))
    rcases lt_or_gt_of_ne ((Group.isUnit x).map signpost).ne_zero with h|h
    · have e : Idele.principal ℚ (-1) * x ∈ cap := by
        refine ⟨mul_mem ?_ hx, ?_⟩
        · rw [Idele.mem_level_empty]
          intro w
          simp [FinPlace.mem_ringUnits, Idele.principal_apply_val]
        · simp [signpost_principal,h]
      refine ⟨⟨_,e⟩,?_⟩
      change IdeleClass.mk ℚ (_ * _) = _
      rw [map_mul, IdeleClass.mk_principal, one_mul]
    · exact ⟨⟨x,hx,h⟩,rfl⟩

theorem isOpen_cap : IsOpen (cap : Set (Idele ℚ)) :=
  (Idele.isOpen_level _).inter (isOpen_lt continuous_const signpost.continuous)

def normal : IdeleClass ℚ →ₜ* cap where
  __ := (MulEquiv.ofBijective capMk capMk_bijective).symm.toMonoidHom
  continuous_toFun := by
    let e := MulEquiv.ofBijective capMk capMk_bijective
    change Continuous ⇑e.symm
    have h : IsOpenMap e :=
      (IdeleClass.isOpenQuotientMap_mk ℚ).isOpenMap.comp
        isOpen_cap.isOpenMap_subtype_val
    apply (h.isQuotientMap capMk.continuous e.surjective).continuous_iff.mpr
    simp [continuous_id]

theorem normal_mk (x : cap) : normal (IdeleClass.mk ℚ x) = x :=
  (MulEquiv.ofBijective capMk capMk_bijective).symm_apply_apply _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
