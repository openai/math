module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag

/-!
# Determinant denominators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix


namespace Fr.Valid

variable {n : Type} [Fintype n] [DecidableEq n]
  {B : Pairing n} {f : Fr n}
  (hf : f.Valid) (hp : B.Positive f.fil)

include hf hp

lemma proj_of_eq {p : ℤ} {x v : n → ℂ}
    (h : f.gram B p *ᵥ x = (f.columns p)ᴴ *ᵥ B.Q *ᵥ v) :
    f.columns p *ᵥ x = B.P f.fil p *ᵥ v := by
  refine hp.eq_P_iff.mpr ⟨⟨x, rfl⟩, ?_⟩
  have hc : f.columns p * f.r p = f.columns p := by rw [columns, mul_assoc, hf.1]
  have he : (f.r p)ᴴ * f.gram B p = (f.columns p)ᴴ * B.Q * f.columns p := by
    rw [gram, mul_add, ←mul_assoc, ←mul_assoc, ←conjTranspose_mul, hc,
      ←mul_assoc _ (1-f.r p)ᴴ, ←conjTranspose_mul, sub_mul, one_mul, hf.1, sub_self]
    simp
  rintro _ ⟨z, rfl⟩
  change star (_ *ᵥ z) ⬝ᵥ _ = star (_ *ᵥ z) ⬝ᵥ _
  rw [adjoint_dot, adjoint_dot, mulVec_mulVec, mulVec_mulVec, ←he,
    ←mulVec_mulVec, h, mulVec_mulVec, ←conjTranspose_mul, hc]

open scoped ComplexOrder in
lemma gram_unit (p : ℤ) : IsUnit (f.gram B p) := by
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective (f.gram B p).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  change _ *ᵥ x = 0 at hx
  have hz : f.columns p *ᵥ x = 0 := by
    rw [hf.proj_of_eq hp (v := 0) (by rw [hx, mulVec_zero, mulVec_zero]), mulVec_zero]
  have ht : (1-f.r p) *ᵥ x = 0 := by
    rw [gram, add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, ← mulVec_mulVec] at hx
    apply dotProduct_star_self_eq_zero.mp
    rw [adjoint_dot, hx, dotProduct_zero]
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at ht
  apply mulVec_injective_iff_isUnit.mpr hf.2
  rw [ht, mulVec_mulVec, mulVec_zero]
  exact hz

lemma gram_det (p : ℤ) : (f.gram B p).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (hf.gram_unit hp p)).ne_zero

lemma den_ne_zero : f.den B ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => hf.gram_det hp p)

lemma gram_proj (p : ℤ) :
    f.columns p * (f.gram B p)⁻¹ * (f.columns p)ᴴ * B.Q = B.P f.fil p := by
  apply Matrix.mulVec_injective
  funext x
  rw [←mulVec_mulVec, ←mulVec_mulVec, ←mulVec_mulVec]
  apply hf.proj_of_eq hp
  rw [mulVec_mulVec, mat_mul_inv (hf.gram_unit hp p), one_mulVec]

lemma pNum_eq {p : ℤ} (h : p ∈ Fr.steps B) :
    f.pNum B p = f.den B • B.P f.fil p := by
  have : (f.gram B p).adjugate = (f.gram B p).det • (f.gram B p)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
      mul_inv_cancel₀ (hf.gram_det hp p), one_smul]
  rw [pNum, this, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, hf.gram_proj hp, smul_smul]
  rw [den, ← Finset.prod_erase_mul _ _ h]

lemma pNum_sub {p : ℤ} (h : p ∈ B.steps) :
    f.pNum B p - f.pNum B (p+1) = f.den B • B.gr f.fil p := by
  change p ∈ Finset.Icc (-(B.L:ℤ)) B.L at h
  rw [Finset.mem_Icc] at h
  rw [hf.pNum_eq hp, hf.pNum_eq hp, ← smul_sub, Pairing.gr]
  all_goals rw [steps, Finset.mem_Icc]; omega

lemma aNum_eq : f.aNum B = f.den B • B.A f.fil := by
  rw [aNum, Pairing.A, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p h => by rw [hf.pNum_sub hp h, smul_comm]

lemma hNum_eq : f.hNum B = f.den B • B.H f.fil := by
  rw [hNum, Pairing.H, Pairing.C, ← mul_smul_comm, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p h => by rw [hf.pNum_sub hp h, smul_comm]

lemma den_act {g D : Mat n} (h : gᴴ * B.Q * g = B.Q + B.Q * D) :
    (f.act g).den B = f.den B * ∏ p ∈ Fr.steps B,
      (1 + B.P f.fil p * D).det := by
  rw [den, den, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have he : (f.act g).gram B p =
      f.gram B p + (f.columns p)ᴴ * B.Q * D * f.columns p := by
    rw [gram, gram, columns_act, conjTranspose_mul, show (f.act g).r = f.r from rfl,
      ← mul_assoc _ g, mul_assoc _ gᴴ, mul_assoc _ _ g, h,
      mul_add, add_mul, ← mul_assoc _ B.Q D, add_right_comm]
  rw [he, det_add_mul _ _ (isUnit_iff_ne_zero.mpr (hf.gram_det hp p)),
    ← mul_assoc _ _ D, ← mul_assoc _ _ B.Q, hf.gram_proj hp]

lemma den_isom {g : Mat n} (h : B.Isom g) :
    (f.act g).den B = f.den B := by
  rw [hf.den_act hp (D := 0) (by rw [h, mul_zero, add_zero])]
  simp

end Fr.Valid
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
