module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.KZPI
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# KZ fractions: scoped complex representation

Elements not expressible as such fractions have no names, of course.
This setup lets us readily use the effective algebra library
e.g. with matrix entries represented by fractions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.KZScope

open KZ

scoped instance : ERep ℂ := ⟨kzFrac⟩

variable [KZPI]

@[effect] lemma dec : Can (decEqE ℂ) := by
  eff_intro (x,h) (y,k)
  eff_apply KZPI.eq
  · eff_apply h
  · eff_apply k

@[effect] lemma ops : Can (fieldOps ℂ) := by
  have hz : Eff (0 : ℂ) := by
    change Eff (0 : periodField)
    eff [KZPI.ops]
  have ho : Eff (1 : ℂ) := by
    change Eff (1 : periodField)
    eff [KZPI.ops]
  have ha : Eff (fun x y : ℂ => x + y) := by
    eff_intro (x,h) (y,k)
    eff_apply KZPI.add x y
    · eff_apply h
    · eff_apply k
  have hm : Eff (fun x y : ℂ => x * y) := by
    eff_intro (x,h) (y,k)
    eff_apply KZPI.mul x y
    · eff_apply h
    · eff_apply k
  have hn : Eff (fun x : ℂ => -x) := KZPI.neg
  have hi : Eff (fun x : ℂ => x⁻¹) := KZPI.inv
  eff

@[effect] lemma from_periodRing : Eff (fun z : periodRing => (z : ℂ)) := by
  eff_intro (z,h)
  eff_apply KZPI.of_kz (z : ℂ)
  eff_apply h

omit [KZPI] in
@[effect] lemma from_periodField : Eff (fun z : periodField => (z : ℂ)) := by
  eff_intro (z,h)
  eff_apply h

variable [KZAPI]

lemma from_exact : Can (ALL z : ℂ, exactC z ⟶ₑ getE z) := by
  eff_intro z h
  eff_apply KZPI.of_kz z
  eff_apply KZAPI.alg z
  eff

@[effect] lemma from_field : Can (
    ALL K : IntermediateField ℚ ℂ, getE (fun z : K => (z : ℂ))) := by
  eff_intro K (z,h)
  eff_apply from_exact
  eff_apply h

@[effect] lemma algebraMap_eff : Can (
    ALL K : IntermediateField ℚ ℂ, getE (algebraMap K ℂ)) := by
  eff_intro K
  eff_apply from_field K

end OAI.NumberTheory.Transcendence.Effective.KZScope
