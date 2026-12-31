module

public import OAI.NumberTheory.Langlands.Jordan.Spectrum
import OAI.NumberTheory.Langlands.Jordan.Unipotent
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Scalar functions on generalized eigenspaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [IsAlgClosed k]

open Module End Function

variable (A : End k V)


theorem internal_max [DecidableEq k] :
    DirectSum.IsInternal A.maxGenEigenspace :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent_maxGenEigenspace A) (iSup_max A (IsAlgClosed.splits _))

@[elab_as_elim]
theorem max_induction {motive : V → Prop} (v : V)
    (gen : ∀ x, ∀ y ∈ A.maxGenEigenspace x, motive y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive v :=
  Submodule.iSup_induction A.maxGenEigenspace (x := v)
    (by rw [iSup_max A (IsAlgClosed.splits _)]; trivial)
    gen (gen 0 0 (zero_mem _)) add

theorem max_ext {W : Type*} [AddCommGroup W] [Module k W] {f g : V →ₗ[k] W}
    (h : ∀ x, ∀ y ∈ A.maxGenEigenspace x, f y = g y) : f = g :=
  LinearMap.ext fun v => max_induction A v h fun x y hx hy => by
    rw [map_add, map_add, hx, hy]

set_option backward.isDefEq.respectTransparency.types false in
theorem weightEnd_exists (φ : k → k) :
    ∃ F : End k V, ∀ x, ∀ y ∈ A.maxGenEigenspace x, F y = φ x • y := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A.maxGenEigenspace) (internal_max A)
  refine ⟨(DirectSum.toModule k k V
    fun x => φ x • (A.maxGenEigenspace x).subtype).comp e.symm.toLinearMap, ?_⟩
  intro x y hy
  have h : e.symm.toLinearMap y = DirectSum.lof k k _ x ⟨y, hy⟩ := by
    apply e.injective
    simp [e]
  rw [LinearMap.comp_apply, h, DirectSum.toModule_lof]
  rfl

/-- Apply scalars to generalized eigenspaces. -/
def weightEnd : (k → k) →ₐ[k] End k V := by
  let F φ := (weightEnd_exists A φ).choose
  have h (φ x y) : y ∈ A.maxGenEigenspace x → F φ y = φ x • y :=
    (weightEnd_exists A φ).choose_spec x y
  exact {
    toFun := F
    map_one' := max_ext A fun x y hy => by simp [h _ _ _ hy]
    map_zero' := max_ext A fun x y hy => by simp [h _ _ _ hy]
    map_add' := fun φ ψ => max_ext A fun x y hy => by simp [h _ _ _ hy, add_smul]
    map_mul' := fun φ ψ => max_ext A fun x y hy => by
      simp [h _ _ _ hy, smul_smul, mul_comm]
    commutes' := fun r => max_ext A fun x y hy => by
      rw [h _ _ _ hy, algebraMap_end_apply]; rfl
  }

theorem weightEnd_apply (φ : k → k) {x : k} {y : V} (hy : y ∈ A.maxGenEigenspace x) :
    weightEnd A φ y = φ x • y :=
  (weightEnd_exists A φ).choose_spec x y hy

@[simp] theorem weightEnd_id : weightEnd A id = ss A :=
  max_ext A fun x y hy => by
    rw [weightEnd_apply _ _ hy, id_eq]
    rwa [eq_comm, ← mem_eigenspace_iff, eigenspace_ss]

variable {A} {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {B : End k W}


theorem map_mem_max_of_smul (f : V →ₗ[k] W) (p : k)
    (hf : ∀ v, B (f v) = p • f (A v)) {x : k} {y : V}
    (hy : y ∈ A.maxGenEigenspace x) :
    f y ∈ B.maxGenEigenspace (p * x) := by
  have h := semiconj_ss f (A := p • A) (B := B) (fun v => by
    rw [LinearMap.smul_apply, map_smul, hf])
  rw [ss_smul] at h
  rw [← eigenspace_ss, mem_eigenspace_iff] at hy ⊢
  rw [← h, LinearMap.smul_apply, hy, smul_smul, map_smul]

theorem weightEnd_smul (f : V →ₗ[k] W) (p b : k)
    (hf : ∀ v, B (f v) = p • f (A v)) (φ ψ : k → k)
    (h : ∀ x, ψ (p * x) = b * φ x) (v : V) :
    weightEnd B ψ (f v) = b • f (weightEnd A φ v) := by
  induction v using max_induction A with
  | gen x v hv =>
    rw [weightEnd_apply _ _ hv, map_smul, smul_smul,
      weightEnd_apply _ _ (map_mem_max_of_smul _ _ hf hv), h]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

theorem semiconj_weightEnd (f : V →ₗ[k] W) (hf : Semiconj f A B) (φ : k → k) :
    Semiconj f (weightEnd A φ) (weightEnd B φ) := by
  intro v
  symm
  rw [weightEnd_smul _ 1 1 (by intro v; rw [hf, one_smul]) φ φ (by simp), one_smul]

theorem commute_weightEnd {B : End k V} (hc : Commute B A) (φ : k → k) :
    Commute B (weightEnd A φ) :=
  LinearMap.ext (semiconj_weightEnd B (fun y => LinearMap.congr_fun hc.eq y) φ)

omit [FiniteDimensional k V] [IsAlgClosed k] in
theorem max_zero (hA : IsUnit A) : A.maxGenEigenspace 0 = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => show v = 0 from ?_
  rw [mem_maxGenEigenspace] at hv
  obtain ⟨n, hn⟩ := hv
  rw [zero_smul, sub_zero] at hn
  obtain ⟨B, h⟩ := hA.pow n
  rw [← h] at hn
  simpa [← mul_apply] using congrArg (B⁻¹).val hn

theorem weightEnd_congr_unit (hA : IsUnit A) {φ ψ : k → k}
    (h : ∀ x, x ≠ 0 → φ x = ψ x) : weightEnd A φ = weightEnd A ψ :=
  max_ext A fun x y hy => by
    by_cases hx : x = 0
    · rw [hx, max_zero hA, Submodule.mem_bot] at hy
      rw [hy, map_zero, map_zero]
    rw [weightEnd_apply _ _ hy, weightEnd_apply _ _ hy, h x hx]

theorem isUnit_weightEnd (hA : IsUnit A) {φ : k → k} (h : ∀ x, x ≠ 0 → φ x ≠ 0) :
    IsUnit (weightEnd A φ) :=
  ⟨⟨_, weightEnd A (φ⁻¹),
    by rw [← map_mul, ← map_one (weightEnd A)]
       exact weightEnd_congr_unit hA (fun x hx => mul_inv_cancel₀ (h x hx)),
    by rw [← map_mul, ← map_one (weightEnd A)]
       exact weightEnd_congr_unit hA (fun x hx => inv_mul_cancel₀ (h x hx))⟩, rfl⟩

omit [IsAlgClosed k] in
/-- Choose base points for scaling orbits, with heights relative to the base. -/
theorem orbits (p : k) (hp : p ≠ 0) (hi : Injective (fun n : ℤ => p ^ n)) :
    ∃ (base : k → k) (ht : k → ℤ), (∀ x, p ^ ht x * base x = x) ∧
      (∀ x, base (p * x) = base x) ∧
      (∀ x, x ≠ 0 → ht (p * x) = 1 + ht x) := by
  let orb (x : k) := Set.range (fun n : ℤ => p ^ n * x)
  have ho (x) : orb (p * x) = orb x := by
    apply Set.Subset.antisymm
    · rintro _ ⟨n, rfl⟩
      exact ⟨n+1, by beta_reduce; rw [zpow_add₀ hp, zpow_one, mul_assoc]⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨n-1, by beta_reduce; rw [← mul_assoc, zpow_sub₀ hp, zpow_one, div_mul_cancel₀ _ hp]⟩
  have hn (x) : (orb x).Nonempty := Set.range_nonempty _
  let base x := (hn x).some
  have hb (x) : base (p * x) = base x := by
    unfold base
    congr 1
    exact ho _
  have he (x) : ∃ n : ℤ, p ^ n * base x = x := by
    obtain ⟨i, hi'⟩ := (hn x).some_mem
    exact ⟨-i, by unfold base; rw [← hi', zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hp)]⟩
  choose ht hh using he
  refine ⟨base, ht, hh, hb, ?_⟩
  intro x hx
  have hb' : base x ≠ 0 := right_ne_zero_of_mul (by rwa [hh])
  apply hi
  apply mul_right_cancel₀ hb'
  beta_reduce
  rw [zpow_add₀ hp, zpow_one, mul_assoc, hh, ← hb, hh]

omit [IsAlgClosed k] in
theorem zpow_natCast_injective [CharZero k] {p : ℕ} (hp : 1 < p) :
    Injective (fun n : ℤ => (p : k) ^ n) := by
  intro i j h
  apply (zpow_right_strictMono₀ (show 1 < (p : ℚ) by exact_mod_cast hp)).injective
  apply Rat.cast_injective (α := k)
  simpa only [Rat.cast_zpow, Rat.cast_natCast]

omit [IsAlgClosed k] in
theorem scale_function (p : k) (hp : p ≠ 0) (hi : Injective (fun n : ℤ => p ^ n))
    (b : k) (hb : b ≠ 0) :
    ∃ φ : k → k, (∀ x, φ (p * x) = b * φ x) ∧ ∀ x, x ≠ 0 → φ x ≠ 0 := by
  classical
  obtain ⟨_, ht, -, -, hh⟩ := orbits p hp hi
  refine ⟨fun x => if x = 0 then 0 else b ^ ht x, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    beta_reduce
    rw [ite_eq_right hx, ite_eq_right (mul_ne_zero hp hx), hh x hx, zpow_add₀ hb, zpow_one]
  · intro x hx
    beta_reduce
    rw [ite_eq_right hx]
    exact zpow_ne_zero _ hb

theorem root_function (p : k) (hp : p ≠ 0)
    {f : ℕ} (hf : 0 < f) (hi : Injective (fun n : ℤ => (p ^ f) ^ n)) :
    ∃ φ : k → k, (∀ x, φ (p ^ f * x) = p * φ x) ∧ (φ ^ f = id) := by
  obtain ⟨b, ht, hb, hbs, hh⟩ := orbits _ (pow_ne_zero _ hp) hi
  choose r hr using (fun x : k => IsAlgClosed.exists_pow_nat_eq x hf)
  let φ (x : k) := p ^ ht x * r (b x)
  have he (x : k) : φ x ^ f = x := by
    unfold φ
    rw [mul_pow, hr, ← zpow_natCast, ← zpow_mul, mul_comm (ht x), zpow_mul, zpow_natCast, hb]
  refine ⟨φ, ?_, funext he⟩
  intro x
  by_cases hx : x = 0
  · rw [hx, mul_zero, eq_zero_of_pow_eq_zero (he 0), mul_zero]
  unfold φ
  rw [hbs, hh x hx, zpow_add₀ hp, zpow_one, mul_assoc]

/-- An element of the double centralizer which scales degree-one operators by `b`. -/
theorem exists_scaling (hA : IsUnit A) (p : k) (hp : p ≠ 0)
    (hi : Injective (fun n : ℤ => p ^ n)) (b : k) (hb : b ≠ 0) :
    ∃ F : End k V, IsUnit F ∧ (∀ C, Commute A C → Commute F C) ∧
      ∀ N : End k V, A * N = p • (N * A) → F * N = b • (N * F) := by
  obtain ⟨φ, h, hne⟩ := scale_function p hp hi b hb
  refine ⟨weightEnd A φ, isUnit_weightEnd hA hne,
    fun C hc => (commute_weightEnd hc.symm φ).symm, fun N hN => ?_⟩
  exact LinearMap.ext (weightEnd_smul N p b (A := A) (B := A) (LinearMap.congr_fun hN) φ φ h)

variable [CharZero k]

/-- Extracting a root compatibly with monodromy. -/
theorem exists_root (hA : IsUnit A) (p f : ℕ) (hp : 1 < p) (hf : 0 < f) :
    ∃ F : End k V, F ^ f = A ∧ (∀ C, Commute A C → Commute F C) ∧
      ∀ N : End k V, A * N = ((p : k) ^ f) • (N * A) → F * N = (p : k) • (N * F) := by
  obtain ⟨A, rfl⟩ := hA
  have hi := zpow_natCast_injective (k := k) (one_lt_pow₀ hp hf.ne')
  simp only [Nat.cast_pow] at hi
  obtain ⟨φ, h, he⟩ := root_function _ (by exact_mod_cast (by omega : p ≠ 0)) hf hi
  obtain ⟨B, hB, -, hBp, -⟩ := root_unipotent k (unipotent_U A) hf
  have bc (C : End k V) (hc : Commute A.val C) : Commute C B :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hB
      (LinearMap.ext (semiconj_U C (A := A) (B := A) (LinearMap.congr_fun hc.symm.eq)))
  refine ⟨weightEnd A.val φ * B, ?_, ?_, ?_⟩
  · rw [(bc _ (commute_weightEnd (.refl _) φ)).mul_pow,
      ← map_pow, he, weightEnd_id, hBp, ← coe_S, ← Units.val_mul, S_mul_U]
  · intro C hc
    exact ((commute_weightEnd hc.symm φ).mul_right (bc _ hc)).symm
  · intro N hN
    have hNc : Commute N B :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute hB
        (LinearMap.ext (semiconj_U_of_smul N ((p : k) ^ f) (A := A) (B := A)
          (LinearMap.congr_fun hN)))
    rw [mul_assoc, ← hNc.eq]
    exact LinearMap.ext fun y => weightEnd_smul N _ _ (A := A.val) (B := A.val)
      (LinearMap.congr_fun hN) φ φ h (B y)

end OAI.NumberTheory.Langlands.Jordan
