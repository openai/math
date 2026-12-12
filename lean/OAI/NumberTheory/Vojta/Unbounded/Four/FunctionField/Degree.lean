module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
import Mathlib.NumberTheory.FunctionField

/-!
# Degree of a function
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open IntermediateField Module

variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F}

@[simp] theorem not_nonconstant_iff :
    ¬Nonconstant x ↔ ∃ a, algebraMap K F a = x := not_not

theorem nonconstant_iff_transcendental : Nonconstant x ↔ Transcendental K x := by
  rw [Transcendental, ← mem_algebraicClosure_iff,
    (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  rfl

theorem Nonconstant.transcendental (hx : Nonconstant x) : Transcendental K x :=
  nonconstant_iff_transcendental.mp hx

theorem Nonconstant.ne (hx : Nonconstant x) (a : K) : x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩

theorem Nonconstant.ne_zero (hx : Nonconstant x) : x ≠ 0 := by simpa using hx.ne 0

theorem Nonconstant.sub_algebraMap (hx : Nonconstant x) (a : K) :
    Nonconstant (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩

theorem Nonconstant.inv (hx : Nonconstant x) : Nonconstant x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩


theorem nonconstant_map_iff (φ : F →ₐ[K] L) :
    Nonconstant (φ x) ↔ Nonconstant x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff

theorem Nonconstant.map (hx : Nonconstant x) (φ : F →ₐ[K] L) : Nonconstant (φ x) :=
  (nonconstant_map_iff φ).mpr hx

theorem Place.nonconstant_of_ord_ne (P : Place F) (h : P.ord x ≠ 0) :
    Nonconstant x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)

variable [IsCurve F]

theorem exists_nonconstant (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ x : F, Nonconstant x := by
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
  exact ⟨x, hx⟩

theorem Nonconstant.finite (hx : Nonconstant x) : Module.Finite K⟮x⟯ F := by
  obtain ⟨y, hy, fin⟩ := IsCurve.exists_nonconstant_finite (F := F)
  let e := RatFunc.algEquivOfTranscendental y hy.transcendental
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental


variable [DivisorTheory]

theorem Nonconstant.fdeg_pos (hx : Nonconstant x) : 0 < fdeg x := by
  have := hx.finite
  rw [hx.fdeg_eq]
  exact finrank_pos

@[simp] theorem fdeg_algebraMap (a : K) : fdeg (algebraMap K F a) = 0 := by simp [fdeg]
@[simp] theorem fdeg_zero : fdeg (0 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_one : fdeg (1 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_neg (x : F) : fdeg (-x) = fdeg x := by simp [fdeg]

theorem fdeg_pos_iff : 0 < fdeg x ↔ Nonconstant x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp at h, Nonconstant.fdeg_pos⟩

@[simp] theorem fdeg_inv (x : F) : fdeg x⁻¹ = fdeg x := by
  by_cases hx : Nonconstant x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [hx.inv.fdeg_eq, hx.fdeg_eq, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap, fdeg_algebraMap]


/-- Product formula on the curve. -/
@[simp] theorem deg_divs (x : F) : deg (divs x) = 0 := by
  have h := deg_poles x⁻¹
  rw [poles_inv, map_add, deg_poles, fdeg_inv] at h
  exact add_eq_left.mp h

theorem Nonconstant.exists_pole (hx : Nonconstant x) : ∃ P : Place F, P.ord x < 0 := by
  have : 0 < deg (poles x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos
  simpa only [poles_apply_pos] using exists_coeff_pos this

theorem Nonconstant.exists_zero (hx : Nonconstant x) : ∃ P : Place F, 0 < P.ord x := by
  simpa using hx.inv.exists_pole

theorem constant_of_reg (h : ∀ P : Place F, P.Reg x) :
    ∃ a, algebraMap K F a = x := by
  by_contra hn
  obtain ⟨P, hp⟩ := Nonconstant.exists_pole hn
  exact hp.not_ge (h P)

theorem nonempty_place (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    Nonempty (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨P, -⟩ := hx.exists_pole
  exact ⟨P⟩

theorem fdeg_eq_one_iff (hx : Nonconstant x) :
    fdeg x = 1 ↔ K⟮x⟯ = ⊤ := by rw [hx.fdeg_eq, finrank_eq_one_iff_eq_top]


variable [IsCurve L]

theorem fdeg_algebraMap_curve [Algebra F L] [IsScalarTower K F L] (x : F) :
    fdeg (algebraMap F L x) = fdeg x * finrank F L := by
  let φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  change fdeg (φ x) = _
  by_cases hx : Nonconstant x
  · rw [(hx.map φ).fdeg_eq, hx.fdeg_eq, finrank_mul_finrank]
    have h : K⟮φ x⟯ = K⟮x⟯.map φ := by rw [adjoin_map, Set.image_singleton]
    rw [h]
    exact (Algebra.finrank_eq_of_equiv_equiv (K⟮x⟯.equivMap φ).toRingEquiv
      (RingEquiv.refl L) rfl).symm
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

theorem surjective_of_fdeg_le (φ : F →ₐ[K] L) (hx : Nonconstant x)
    (h : fdeg (φ x) ≤ fdeg x) : Function.Surjective φ := by
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ => (φ.commutes _).symm
  have hp := (hx.map φ).fdeg_pos
  have he : fdeg (φ x) = fdeg x * finrank F L := fdeg_algebraMap_curve x
  have hr : finrank F L = 1 := by
    rw [he] at h hp
    exact le_antisymm ((Nat.mul_le_mul_left_iff hx.fdeg_pos).mp (by simpa))
      (Nat.pos_of_mul_pos_left hp)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2

end OAI.NumberTheory.Vojta.Unbounded.Four
