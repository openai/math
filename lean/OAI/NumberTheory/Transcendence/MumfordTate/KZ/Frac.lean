module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Hull
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.KZPI
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffCert

/-!
# KZ field algorithms from the raw relation oracle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective


open KZ

/-- Relation oracle for fractions of periods. -/
class FracOracle : Prop where
  oracle : Can (oracles kzFrac)

namespace FracOracle

variable [ESATheory]

attribute [local effect] kzFrac.of_kz

@[local effect] lemma zero : Can (kzFrac 0) := by eff
@[local effect] lemma one : Can (kzFrac 1) := by eff

@[local effect] lemma neg : Can (ALL z, kzFrac z ⟶ₑ kzFrac (-z)) := by
  eff_intro z h
  eff_obtain x y e := h
  rw [e, ← neg_div]
  eff [kzFrac.mk]

omit [ESATheory] in
@[local effect] lemma inv : Can (ALL z, kzFrac z ⟶ₑ kzFrac z⁻¹) := by
  eff_intro z h
  eff_obtain x y e := h
  rw [e, inv_div]
  eff [kzFrac.mk]

@[local effect] lemma mul : Can (ALL z w, kzFrac z ⟶ₑ kzFrac w ⟶ₑ kzFrac (z*w)) := by
  eff_intro z w h k
  eff_obtain x y e := h
  eff_obtain u v f := k
  rw [e, f, div_mul_div_comm]
  eff [kzFrac.mk]

variable [PIAPI] [FracOracle]

omit [ESATheory] in
lemma eq : Can (ALL z w, kzFrac z ⟶ₑ kzFrac w ⟶ₑ getE (z = w)) := by
  eff_apply oracles.eq kzFrac
  eff_apply FracOracle.oracle

@[local effect] lemma add : Can (ALL z w, kzFrac z ⟶ₑ kzFrac w ⟶ₑ kzFrac (z+w)) := by
  eff_intro z w h k
  eff_obtain x y e := h
  eff_obtain u v f := k
  eff_cases hy : y = 0
  · eff [eq]
  · rw [e, hy, div_zero, zero_add]
    eff
  eff_cases hv : v = 0
  · eff [eq]
  · rw [f, hv, div_zero, add_zero]
    eff
  rw [e, f, div_add_div _ _ hy hv]
  eff [kzFrac.mk]

omit [ESATheory] [PIAPI] [FracOracle] in
@[local effect] lemma coe : Can (INPUT z : periodField, kzFrac z) := by
  eff_intro (z, h)
  eff_apply h

lemma ops [Rect.PolyAPI] : Can (enumField periodField) := by
  have z : Eff (0 : periodField) := zero
  have o : Eff (1 : periodField) := one
  have a : Eff (fun x y : periodField => x+y) := by
    eff_intro x y; eff_apply add x y <;> eff
  have m : Eff (fun x y : periodField => x*y) := by
    eff_intro x y; eff_apply mul x y <;> eff
  have n : Eff (fun x : periodField => -x) := by
    eff_intro x; eff_apply neg x; eff
  have i : Eff (fun x : periodField => x⁻¹) := by
    eff_intro x; eff_apply inv x; eff
  have d : Can (decEqE periodField) := by
    eff_intro x y
    rw [Subtype.ext_iff]
    eff [eq]
  eff

theorem assemblyStep [Rect.PolyAPI] : KZPI where
  oracle := by
    eff_intro' ι x +_ +h
    eff_apply FracOracle.oracle ι x
    · eff
    · eff_apply h
  of_kz := kzFrac.of_kz
  eq := eq
  neg := neg
  add := add
  mul := mul
  inv := inv
  ops := ops
  lift := kzFrac.lift

end FracOracle
end OAI.NumberTheory.Transcendence.Effective
