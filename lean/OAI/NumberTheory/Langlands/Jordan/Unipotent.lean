module

public import OAI.NumberTheory.Langlands.Jordan.SemisimplePart
import Mathlib.Dynamics.Newton

/-!
# Unipotent part of an invertible operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [PerfectField k]

open Module End Function

variable (A : (End k V)ˣ)

/-- Semisimple part as a unit. -/
def S : (End k V)ˣ where
  val := ss A.val
  inv := ss (A⁻¹).val
  val_inv := by
    have h : Commute A.val (A⁻¹).val := by simp [Commute, SemiconjBy]
    rw [← ss_mul h]
    simp
  inv_val := by
    have h : Commute A.val (A⁻¹).val := by simp [Commute, SemiconjBy]
    rw [← ss_mul h.symm]
    simp

theorem coe_S : (S A).val = ss A.val := rfl

/-- Multiplicative unipotent part. -/
def U : (End k V)ˣ := (S A)⁻¹ * A

theorem commute_S : Commute A (S A) :=
  Units.ext (commute_ss_self A.val)

theorem commute_U : Commute A (U A) :=
  (commute_S A).inv_right.mul_right (.refl _)

theorem commute_S_U : Commute (S A) (U A) :=
  (Commute.refl _).inv_right.mul_right (commute_S A).symm

theorem S_mul_U : S A * U A = A := by rw [U, mul_inv_cancel_left]

theorem U_mul_S : U A * S A = A := by rw [← (commute_S_U A).eq, S_mul_U]

@[simp] theorem S_inv : S A⁻¹ = (S A)⁻¹ := Units.ext rfl

@[simp] theorem S_zpow (n : ℤ) : S (A ^ n) = S A ^ n := by
  have h (m : ℕ) : S (A ^ m) = S A ^ m := by
    apply Units.ext; simp [coe_S]
  cases n with
  | ofNat n => exact h n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, S_inv, h]

@[simp] theorem S_pow (n : ℕ) : S (A ^ n) = S A ^ n := by simpa using S_zpow A n

@[simp] theorem U_zpow (n : ℤ) : U (A ^ n) = U A ^ n := by
  rw [U, U, S_zpow, (commute_S A).symm.inv_left.mul_zpow, inv_zpow]

@[simp] theorem U_pow (n : ℕ) : U (A ^ n) = U A ^ n := by simpa using U_zpow A n

@[simp] theorem S_S : S (S A) = S A := Units.ext (ss_ss A.val)

variable {A}

theorem S_mul {B : (End k V)ˣ} (h : Commute A B) : S (A * B) = S A * S B :=
  Units.ext (ss_mul (show Commute A.val B.val from congrArg Units.val h.eq))

theorem S_eq_self : S A = A ↔ A.val.IsSemisimple :=
  Units.ext_iff.trans ss_eq_self

theorem S_eq_one : S A = 1 ↔ IsNilpotent (A.val - 1) :=
  Units.ext_iff.trans ss_eq_one

theorem U_eq_one : U A = 1 ↔ A.val.IsSemisimple := by
  rw [← S_eq_self, U, inv_mul_eq_one]

variable (A)

theorem S_U : S (U A) = 1 := by
  rw [U, S_mul (commute_S A).symm.inv_left, S_inv, S_S, inv_mul_cancel]

theorem unipotent_U : IsNilpotent ((U A).val - 1) :=
  S_eq_one.mp (S_U A)

/-- Characterization by removing a commuting unipotent factor. -/
theorem U_eq (B : (End k V)ˣ) (hc : Commute A B) (hb : IsNilpotent (B.val - 1))
    (hs : (A * B⁻¹).val.IsSemisimple) :
    U A = B := by
  have h := S_eq_self.mpr hs
  rw [S_mul hc.inv_right, S_inv, S_eq_one.mpr hb, inv_one, mul_one] at h
  rw [U, h]
  simp

variable {A} {W : Type*} [AddCommGroup W] [Module k W]
  {B : (End k W)ˣ}

omit [FiniteDimensional k V] [PerfectField k] in
theorem semiconj_unit_inv (f : V → W) (hf : Semiconj f A.val B.val) :
    Semiconj f (A⁻¹).val (B⁻¹).val := by
  intro v
  have h := hf ((A⁻¹).val v)
  rw [← mul_apply, Units.mul_inv, one_apply] at h
  rw [h, ← mul_apply, Units.inv_mul, one_apply]

omit [FiniteDimensional k V] [PerfectField k] in
theorem semiconj_unit_zpow (f : V → W) (hf : Semiconj f A.val B.val) (n : ℤ) :
    Semiconj f (A ^ n).val (B ^ n).val := by
  have hp (m : ℕ) : Semiconj f (A ^ m).val (B ^ m).val := by
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ, pow_succ, Units.val_mul, Units.val_mul, mul_apply, mul_apply, ih, hf]
  cases n with
  | ofNat n => exact hp n
  | negSucc n => exact semiconj_unit_inv _ (hp (n+1))

variable [FiniteDimensional k W]

theorem semiconj_U (f : V →ₗ[k] W) (hf : Semiconj f A.val B.val) :
    Semiconj f (U A).val (U B).val := by
  have hs : Semiconj f (S A).val (S B).val := semiconj_ss f hf
  intro v
  rw [U, U, Units.val_mul, Units.val_mul, mul_apply, mul_apply,
    semiconj_unit_inv _ hs, hf]

/-- Intertwining up to a scalar (target action is scalar times source). -/
theorem semiconj_U_of_smul (f : V →ₗ[k] W) (x : k)
    (hf : ∀ v, B.val (f v) = x • f (A.val v)) :
    Semiconj f (U A).val (U B).val := by
  have hs := semiconj_ss (A := x • A.val) (B := B.val) f (fun v => by
    rw [LinearMap.smul_apply, map_smul, hf])
  rw [ss_smul, ← coe_S, ← coe_S] at hs
  intro v
  have h := hs ((U A).val v)
  rw [LinearMap.smul_apply, ← mul_apply, ← Units.val_mul, S_mul_U, map_smul, ← hf] at h
  rw [show U B = (S B)⁻¹ * B from rfl, Units.val_mul, mul_apply, h, ← mul_apply, Units.inv_mul, one_apply]

end OAI.NumberTheory.Langlands.Jordan

/-!
## Roots of unipotent elements
-/

namespace OAI.NumberTheory.Langlands.Jordan


open Algebra Polynomial

private theorem root_comm {R : Type*} [CommRing R] (a : R) (ha : IsNilpotent (a - 1))
    (n : ℕ) (hn : IsUnit (n : R)) :
    ∃! b, IsNilpotent (b - 1) ∧ b ^ n = a := by
  let p := X ^ n - C a
  have h : IsNilpotent (aeval (1 : R) p) := by
    simpa [p] using ha.neg
  have h' : IsUnit (aeval (1 : R) (derivative p)) := by
    simpa [p, derivative_X_pow] using hn
  have he (b : R) : IsNilpotent (b - 1) ↔ IsNilpotent (1 - b) := by
    rw [← neg_sub, isNilpotent_neg_iff]
  simpa [p, sub_eq_zero, ← he] using
    existsUnique_nilpotent_sub_and_aeval_eq_zero h h'

variable (k : Type*) [Field k] [CharZero k] {R : Type*} [Ring R] [Algebra k R]
  {a : R} {n : ℕ}

open scoped IsMulCommutative in
private theorem local_root {r : R} (h : a ∈ adjoin k {r}) (ha : IsNilpotent (a - 1))
    (hn : 0 < n) :
    ∃! b : R, b ∈ adjoin k {r} ∧ IsNilpotent (b - 1) ∧ b ^ n = a := by
  have down (c : adjoin k {r}) (hc : IsNilpotent (c.val - 1)) : IsNilpotent (c - 1) := by
    obtain ⟨m, hm⟩ := hc
    exact ⟨m, Subtype.ext hm⟩
  have hn' : IsUnit (n : adjoin k {r}) := by
    rw [← map_natCast (algebraMap k _)]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')).map _
  obtain ⟨b, ⟨hb, he⟩, hu⟩ := root_comm (⟨a, h⟩ : adjoin k {r}) (down _ ha) n hn'
  refine ⟨b.val, ⟨b.property, ?_, congrArg Subtype.val he⟩, ?_⟩
  · obtain ⟨m, hm⟩ := hb
    exact ⟨m, congrArg Subtype.val hm⟩
  · rintro c ⟨hc, hc', hc''⟩
    exact congrArg Subtype.val (hu ⟨c, hc⟩ ⟨down _ hc', Subtype.ext hc''⟩)

theorem root_unipotent (ha : IsNilpotent (a - 1)) (hn : 0 < n) :
    ∃ b ∈ adjoin k {a}, IsNilpotent (b - 1) ∧ b ^ n = a ∧
      ∀ c : R, IsNilpotent (c - 1) → c ^ n = a → c = b := by
  obtain ⟨b, ⟨hb, hb', he⟩, -⟩ := local_root k (self_mem_adjoin_singleton k a) ha hn
  refine ⟨b, hb, hb', he, ?_⟩
  intro c hc h
  have hc' := self_mem_adjoin_singleton k c
  have hmem : a ∈ adjoin k {c} := h ▸ pow_mem hc' n
  have hle : adjoin k {a} ≤ adjoin k {c} :=
    adjoin_le (Set.singleton_subset_iff.mpr hmem)
  exact (local_root k hmem ha hn).unique ⟨hc', hc, h⟩ ⟨hle hb, hb', he⟩

omit [Algebra k R] in
theorem unipotent_pow (ha : IsNilpotent (a - 1)) (n : ℕ) :
    IsNilpotent (a ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Commute (a - 1) (a ^ n) :=
      ((Commute.refl a).pow_right n).sub_left (.one_left _)
    rw [pow_succ', show a * a ^ n - 1 = (a - 1) * a ^ n + (a ^ n - 1) by
      rw [sub_mul, one_mul]; abel]
    exact ((hc.mul_left (.refl _)).sub_right (.one_right _)).isNilpotent_add
      (hc.isNilpotent_mul_right ha) ih

theorem mem_adjoin_pow (ha : IsNilpotent (a - 1)) (hn : 0 < n) :
    a ∈ adjoin k {a ^ n} := by
  obtain ⟨_, hb, _, _, h⟩ := root_unipotent k (unipotent_pow ha n) hn
  exact (h a ha rfl).symm ▸ hb

include k in
theorem pow_injective_unipotent {b : R} (ha : IsNilpotent (a - 1)) (hb : IsNilpotent (b - 1))
    (hn : 0 < n) (h : a ^ n = b ^ n) : a = b := by
  obtain ⟨_, _, _, _, hu⟩ := root_unipotent k (unipotent_pow ha n) hn
  exact (hu a ha rfl).trans (hu b hb h.symm).symm

include k in
theorem pow_injective_unipotent_unit {a b : Rˣ} (ha : IsNilpotent (a.val - 1))
    (hb : IsNilpotent (b.val - 1)) (hn : 0 < n) (h : a ^ n = b ^ n) : a = b :=
  Units.ext (pow_injective_unipotent k ha hb hn (by simpa using congrArg Units.val h))

include k in
theorem zpow_injective_unipotent {a b : Rˣ} (ha : IsNilpotent (a.val - 1))
    (hb : IsNilpotent (b.val - 1)) {i : ℤ} (hi : i ≠ 0) (h : a ^ i = b ^ i) : a = b := by
  cases i with
  | ofNat n =>
    change (n : ℤ) ≠ 0 at hi
    exact pow_injective_unipotent_unit k ha hb (n := n) (by omega) h
  | negSucc n => exact pow_injective_unipotent_unit k ha hb (Nat.succ_pos _) (inv_injective h)

open Module End

variable {k} {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem semisimple_zpow_iff (A : (End k V)ˣ) {i : ℤ} (hi : i ≠ 0) :
    (A ^ i).val.IsSemisimple ↔ A.val.IsSemisimple := by
  rw [← U_eq_one, ← U_eq_one, U_zpow]
  constructor
  · intro h
    exact zpow_injective_unipotent k (unipotent_U A) (by simp) hi (by rwa [one_zpow])
  · intro h; rw [h, one_zpow]

theorem semisimple_pow_iff {A : End k V} (hA : IsUnit A) (hn : 0 < n) :
    (A ^ n).IsSemisimple ↔ A.IsSemisimple := by
  obtain ⟨A, rfl⟩ := hA
  have h := semisimple_zpow_iff A (i := n) (by omega)
  rwa [zpow_natCast, Units.val_pow_eq_pow_val] at h

end OAI.NumberTheory.Langlands.Jordan
