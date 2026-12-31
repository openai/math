module

public import OAI.NumberTheory.Langlands.Jordan.Nullity
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Operations compatible with nullity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Function

variable (A : End k V)

theorem gen_smul {a : k} (ha : a ≠ 0) (x : k) (n : ℕ) :
    (a • A).genEigenspace (a * x) n = A.genEigenspace x n := by
  rw [genEigenspace_nat, genEigenspace_nat, mul_smul, ← smul_sub, smul_pow]
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.smul_apply,
    smul_eq_zero_iff_right (pow_ne_zero _ ha)]

theorem nullity_smul {a : k} (ha : a ≠ 0) (x : k) (n : ℕ) :
    nullity (a • A) (a * x) n = nullity A x n := by
  rw [nullity, nullity, gen_smul A ha]

theorem count_smul {a : k} (ha : a ≠ 0) (x : k) (m : ℕ) :
    count (a • A) (a * x) m = count A x m := by
  simp only [count, nullity_smul A ha]

theorem semisimpleAt_smul [FiniteDimensional k V] {a : k} (ha : a ≠ 0) (x : k) :
    SemisimpleAt (a • A) (a * x) ↔ SemisimpleAt A x := by
  simp only [semisimpleAt_iff_nullity, nullity_smul A ha]

variable {W : Type*} [AddCommGroup W] [Module k W] (B : End k W)

theorem gen_prodMap (x : k) (n : ℕ) :
    genEigenspace (LinearMap.prodMap A B) x n =
      (A.genEigenspace x n).prod (B.genEigenspace x n) := by
  rw [genEigenspace_nat, genEigenspace_nat, genEigenspace_nat]
  have hf : Semiconj (LinearMap.fst k V W) (LinearMap.prodMap A B) A := fun _ => rfl
  have hs : Semiconj (LinearMap.snd k V W) (LinearMap.prodMap A B) B := fun _ => rfl
  ext z
  rw [LinearMap.mem_ker, Prod.ext_iff, Submodule.mem_prod, LinearMap.mem_ker, LinearMap.mem_ker]
  change _ ↔ ((A - x • (1 : End k V)) ^ n) (LinearMap.fst k V W z) = 0 ∧
    ((B - x • (1 : End k W)) ^ n) (LinearMap.snd k V W z) = 0
  rw [← intertwine_shift_pow _ hf, ← intertwine_shift_pow _ hs]
  rfl

theorem nullity_prodMap [FiniteDimensional k V] [FiniteDimensional k W] (x : k) (n : ℕ) :
    nullity (LinearMap.prodMap A B) x n = nullity A x n + nullity B x n := by
  rw [nullity, gen_prodMap, nullity, nullity, ← finrank_prod]
  refine LinearEquiv.finrank_eq
    { toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
      invFun := fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable {ι : Type*} {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  (f : ∀ i, End k (U i))

theorem mem_gen_piMap (x : k) (n : ℕ) (z : ∀ i, U i) :
    z ∈ genEigenspace (LinearMap.piMap f) x n ↔ ∀ i, z i ∈ (f i).genEigenspace x n := by
  rw [genEigenspace_nat, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun i => ?_
  have hf : Semiconj (LinearMap.proj i) (LinearMap.piMap f) (f i) := fun _ => rfl
  rw [genEigenspace_nat, LinearMap.mem_ker]
  exact iff_of_eq (congrArg (· = 0) (intertwine_shift_pow _ hf x n z))

theorem nullity_piMap [Fintype ι] [∀ i, FiniteDimensional k (U i)] (x : k) (n : ℕ) :
    nullity (LinearMap.piMap f) x n = ∑ i, nullity (f i) x n := by
  unfold nullity
  rw [← finrank_pi_fintype]
  exact LinearEquiv.finrank_eq
    { toFun := fun z i => ⟨z.val i, (mem_gen_piMap f x n _).mp z.property i⟩
      invFun := fun z => ⟨fun i => (z i).val,
        (mem_gen_piMap f x n _).mpr fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end OAI.NumberTheory.Langlands.Jordan

/-!
## Nullities of inverses and duals
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Function


section

variable (A : End k V)

theorem dual_pow (n : ℕ) :
    (A.dualMap : End k (Dual k V)) ^ n = (A ^ n).dualMap := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, ih, pow_succ']; rfl

theorem dual_shift (x : k) :
    (A.dualMap : End k (Dual k V)) - x • 1 = (A - x • 1).dualMap := by
  ext z v
  change z (A v) - x • z v = z (A v - x • v)
  rw [map_sub, map_smul]

variable [FiniteDimensional k V]

theorem nullity_dual (x : k) (n : ℕ) :
    nullity A.dualMap x n = nullity A x n := by
  rw [nullity_eq, dual_shift, dual_pow, LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  exact Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualAnnihilator_eq _).trans
    (rank_add_nullity A x n).symm)

theorem semisimpleAt_dual (x : k) : SemisimpleAt A.dualMap x ↔ SemisimpleAt A x := by
  simp only [semisimpleAt_iff_nullity, nullity_dual]

end

section
variable {W : Type*} [AddCommGroup W] [Module k W] {A : End k V} {B : End k W}
  (f : V →ₗ[k] W) (hf : Semiconj f A B)
include hf

theorem semiconj_dualMap : Semiconj f.dualMap B.dualMap A.dualMap := by
  intro z
  ext v
  exact congrArg z (hf v).symm

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem nullity_le_of_surjective (hs : Surjective f) (x : k) (n : ℕ) :
    nullity B x n ≤ nullity A x n := by
  rw [← nullity_dual, ← nullity_dual A]
  exact nullity_le_of_injective f.dualMap (semiconj_dualMap f hf)
    (LinearMap.dualMap_injective_of_surjective hs) x n

theorem SemisimpleAt.of_surjective (hs : Surjective f) {x : k}
    (h : SemisimpleAt A x) : SemisimpleAt B x := by
  rw [← semisimpleAt_dual] at h ⊢
  exact h.of_injective f.dualMap (semiconj_dualMap f hf)
    (LinearMap.dualMap_injective_of_surjective hs)

end

variable (A B : End k V) (hab : A * B = 1) (hba : B * A = 1)
include hab hba

theorem gen_inv (x : k) (n : ℕ) :
    A.genEigenspace x n = B.genEigenspace x⁻¹ n := by
  rw [genEigenspace_nat, genEigenspace_nat]
  have c : Commute A B := hab.trans hba.symm
  have hpow : A ^ n * B ^ n = 1 := by rw [← c.mul_pow, hab, one_pow]
  have ha : Injective (A ^ n : End k V) := by
    apply LeftInverse.injective (g := (B ^ n : End k V))
    intro v
    rw [← mul_apply, ← c.symm.mul_pow, hba, one_pow, one_apply]
  by_cases hx : x = 0
  · have hb : Injective (B ^ n : End k V) :=
      LeftInverse.injective (g := (A ^ n : End k V))
        (fun v => by rw [← mul_apply, hpow, one_apply])
    rw [hx, inv_zero, zero_smul, sub_zero, sub_zero,
      LinearMap.ker_eq_bot.mpr ha, LinearMap.ker_eq_bot.mpr hb]
  have hc : Commute A (B - x⁻¹ • 1) := c.sub_right ((Commute.one_right A).smul_right _)
  have he : A * (B - x⁻¹ • 1) = (-x⁻¹) • (A - x • 1) := by
    rw [mul_sub, hab, mul_smul_comm, mul_one, neg_smul, smul_sub, smul_smul,
      inv_mul_cancel₀ hx, one_smul, neg_sub]
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  conv_rhs =>
    rw [← ha.eq_iff, map_zero, ← mul_apply, ← hc.mul_pow, he, smul_pow,
      LinearMap.smul_apply, smul_eq_zero_iff_right (by simp [hx])]

theorem nullity_inv (x : k) (n : ℕ) :
    nullity A x n = nullity B x⁻¹ n := by
  rw [nullity, nullity, gen_inv A B hab hba]

theorem semisimpleAt_inv [FiniteDimensional k V] (x : k) :
    SemisimpleAt A x ↔ SemisimpleAt B x⁻¹ := by
  simp only [semisimpleAt_iff_nullity, nullity_inv A B hab hba]

end OAI.NumberTheory.Langlands.Jordan
