module

public import OAI.NumberTheory.Transcendence.Shared.Logs
import Mathlib.RingTheory.Localization.Finiteness

/-! # Multiplicative classes

The group of nonzero complex numbers modulo nonzero algebraic numbers, viewed
as a rational vector space (`MClass`). We implement it via logarithms, so it
inherits its vector-space structure from ℂ. `mclass` sends a nonzero number
to its class (and is extended by zero). We identify the quotient of the usual
unit groups and provide tools for expressing class relations by monomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

/-- The rational vector space ℂˣ/qbarˣ. -/
abbrev MClass := ℂ ⧸ logSpace

/-- Exponential composed with taking multiplicative class. -/
def MClass.exp : ℂ →ₗ[ℚ] MClass := logSpace.mkQ

/-- Multiplicative class modulo nonzero algebraics. Extended to zero by value zero. -/
def mclass (x : ℂ) : MClass := MClass.exp (Complex.log x)

variable {x y : ℂ}

/-! ## The quotient homomorphism -/

@[simp] theorem mclass_zero : mclass 0 = 0 := by simp [mclass]

@[simp] theorem mclass_one : mclass 1 = 0 := by simp [mclass]

theorem MClass.exp_eq_zero : MClass.exp x = 0 ↔ Complex.exp x ∈ qbar :=
  Submodule.Quotient.mk_eq_zero logSpace

theorem mclass_exp (x : ℂ) : mclass (Complex.exp x) = MClass.exp x := by
  rw [mclass, ← sub_eq_zero, ← map_sub, MClass.exp_eq_zero, Complex.exp_sub,
    Complex.exp_log (Complex.exp_ne_zero x), div_self (Complex.exp_ne_zero x)]
  exact qbar.one_mem

theorem exists_mclass (m : MClass) : ∃ x : ℂ, x ≠ 0 ∧ mclass x = m := by
  obtain ⟨x, rfl⟩ := logSpace.mkQ_surjective m
  exact ⟨_, Complex.exp_ne_zero _, mclass_exp x⟩

theorem mclass_eq_zero : mclass x = 0 ↔ x ∈ qbar := by
  by_cases h : x = 0
  · simp [h]
  rw [mclass, MClass.exp_eq_zero, Complex.exp_log h]

theorem mclass_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass (x * y) = mclass x + mclass y := by
  rw [← Complex.exp_log hx, ← Complex.exp_log hy, ← Complex.exp_add,
    mclass_exp, mclass_exp, mclass_exp, map_add]

@[simp] theorem mclass_inv (x : ℂ) : mclass x⁻¹ = - mclass x := by
  by_cases h : x = 0
  · simp [h]
  rw [eq_neg_iff_add_eq_zero, ← mclass_mul (inv_ne_zero h) h, inv_mul_cancel₀ h, mclass_one]

theorem mclass_div (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass (x / y) = mclass x - mclass y := by
  rw [div_eq_mul_inv, mclass_mul hx (inv_ne_zero hy), mclass_inv, sub_eq_add_neg]

theorem mclass_eq_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass x = mclass y ↔ x / y ∈ qbar := by
  rw [← mclass_eq_zero, mclass_div hx hy, sub_eq_zero]

theorem mclass_eq_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    mclass x = mclass y ↔ ∃ c : qbar, x = (c : ℂ) * y := by
  rw [mclass_eq_iff hx hy]
  exact ⟨fun h => ⟨⟨_, h⟩, (div_mul_cancel₀ _ hy).symm⟩,
    fun ⟨c, h⟩ => (div_eq_iff hy).mpr h ▸ c.2⟩

theorem mclass_mul_left (hx : x ≠ 0) (ha : x ∈ qbar) (y : ℂ) :
    mclass (x * y) = mclass y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mclass_mul hx hy, mclass_eq_zero.mpr ha, zero_add]

@[simp] theorem mclass_neg (x : ℂ) : mclass (-x) = mclass x := by
  simpa using mclass_mul_left (x := -1) (neg_ne_zero.mpr one_ne_zero) (by simp) x

@[simp] theorem mclass_pow (x : ℂ) (n : ℕ) : mclass (x ^ n) = n • mclass x := by
  by_cases hx : x = 0
  · cases n <;> simp [hx]
  rw [← Complex.exp_log hx, ← Complex.exp_nat_mul, mclass_exp, mclass_exp,
    ← nsmul_eq_mul, map_nsmul]

@[simp] theorem mclass_zpow (x : ℂ) (n : ℤ) : mclass (x ^ n) = n • mclass x := by
  cases n <;> simp

theorem mclass_cpow (x : ℂ) (r : ℚ) :
    mclass (x ^ (r : ℂ)) = r • mclass x := by
  by_cases hx : x = 0
  · by_cases hr : r = 0
    · simp [hr]
    · simp [hx, Complex.zero_cpow (show (r : ℂ) ≠ 0 by exact_mod_cast hr)]
  rw [Complex.cpow_def_of_ne_zero hx, mclass_exp, mul_comm, ← Rat.smul_def, map_smul]
  rfl

theorem mclass_prod {ι : Type*} {s : Finset ι} {f : ι → ℂ} (h : ∀ i ∈ s, f i ≠ 0) :
    mclass (∏ i ∈ s, f i) = ∑ i ∈ s, mclass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hmem ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨ha, hs⟩ := h
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem,
      mclass_mul ha (Finset.prod_ne_zero_iff.mpr hs), ih hs]

namespace MClass

/-- Homomorphism on units. -/
def hom : ℂˣ →* Multiplicative MClass where
  toFun x := Multiplicative.ofAdd (mclass x)
  map_one' := congrArg Multiplicative.ofAdd mclass_one
  map_mul' x y := congrArg Multiplicative.ofAdd (mclass_mul x.ne_zero y.ne_zero)

theorem hom_surjective : Function.Surjective hom := by
  intro c
  obtain ⟨x, hx, he⟩ := exists_mclass (Multiplicative.toAdd c)
  exact ⟨Units.mk0 x hx, congrArg Multiplicative.ofAdd he⟩

/-- Copy of qbarˣ inside ℂˣ. -/
def algebraicUnits : Subgroup ℂˣ := (Units.map qbar.val.toMonoidHom).range

theorem mem_algebraicUnits (u : ℂˣ) : u ∈ algebraicUnits ↔ (u : ℂ) ∈ qbar := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (v : qbar).2
  · intro h
    let a : qbar := ⟨u, h⟩
    exact ⟨Units.mk0 a (fun he => u.ne_zero (congrArg Subtype.val he)), Units.ext rfl⟩

theorem ker_hom : hom.ker = algebraicUnits := by
  ext
  rw [mem_algebraicUnits]
  exact mclass_eq_zero

/-- Identification with the group quotient. -/
def equiv : ℂˣ ⧸ algebraicUnits ≃* Multiplicative MClass :=
  (QuotientGroup.quotientMulEquivOfEq ker_hom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective hom hom_surjective)

theorem equiv_mk (u : ℂˣ) : equiv (u : ℂˣ ⧸ algebraicUnits) =
    Multiplicative.ofAdd (mclass u) := rfl

/-! ## Functoriality -/

section Lift

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (f : ℂ → V)
  (hf : ∀ x y : ℂ, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
  (h0 : ∀ x ∈ qbar, x ≠ 0 → f x = 0)

/-- Descend a multiplicative-to-additive function killing algebraic numbers. -/
def lift : MClass →ₗ[ℚ] V :=
  let g : ℂ →+ V :=
    { toFun := fun x => f (Complex.exp x)
      map_zero' := by rw [Complex.exp_zero]; exact h0 1 qbar.one_mem one_ne_zero
      map_add' := fun x y => by
        rw [Complex.exp_add]
        exact hf _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) }
  logSpace.liftQ { g with map_smul' := map_rat_smul g }
    (fun _ hx => h0 _ hx (Complex.exp_ne_zero _))

theorem lift_exp (x : ℂ) : lift f hf h0 (exp x) = f (Complex.exp x) := rfl

theorem lift_mclass (hx : x ≠ 0) : lift f hf h0 (mclass x) = f x := by
  rw [mclass, lift_exp, Complex.exp_log hx]

end Lift

def map (f : ℂ →ₐ[ℚ] ℂ) : MClass →ₗ[ℚ] MClass :=
  lift (fun x => mclass (f x))
    (by
      intro x y hx hy
      rw [map_mul, mclass_mul ((map_ne_zero f).mpr hx) ((map_ne_zero f).mpr hy)])
    (fun _ hx _ => mclass_eq_zero.mpr ((map_mem_algebraicClosure_iff f).mpr hx))

@[simp] theorem map_mclass (f : ℂ →ₐ[ℚ] ℂ) (x : ℂ) :
    map f (mclass x) = mclass (f x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [map, lift_mclass _ _ _ hx]

theorem map_injective (f : ℂ →ₐ[ℚ] ℂ) : Function.Injective (map f) := by
  rw [injective_iff_map_eq_zero]
  intro m
  obtain ⟨x, _, rfl⟩ := exists_mclass m
  rw [map_mclass, mclass_eq_zero, mclass_eq_zero]
  exact (map_mem_algebraicClosure_iff f).mp

def mapEquiv (f : ℂ ≃ₐ[ℚ] ℂ) : MClass ≃ₗ[ℚ] MClass where
  __ := map f.toAlgHom
  invFun := map f.symm.toAlgHom
  left_inv m := by
    obtain ⟨x, _, rfl⟩ := exists_mclass m
    simp
  right_inv m := by
    obtain ⟨x, _, rfl⟩ := exists_mclass m
    simp

def conj : MClass ≃ₗ[ℚ] MClass := mapEquiv (Complex.conjAe.restrictScalars ℚ)

end MClass

open scoped ComplexConjugate in
theorem mclass_conj (x : ℂ) : mclass (conj x) = MClass.conj (mclass x) :=
  (MClass.map_mclass (Complex.conjAe.restrictScalars ℚ).toAlgHom x).symm

/-! ## Spans and monomials -/

open Set

theorem mem_span_rat_iff {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Set V} {v : V} :
    v ∈ Submodule.span ℚ s ↔ ∃ n : ℕ, 0 < n ∧ n • v ∈ Submodule.span ℤ s := by
  constructor
  · intro hv
    obtain ⟨⟨z, hz⟩, h⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors ℤ) ℚ _ _ hv
    refine ⟨z.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hz), ?_⟩
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases abs_choice z with e | e
    · rw [e]; exact h
    · rw [e, neg_smul]; exact neg_mem h
  · rintro ⟨n, hn, h⟩
    apply (Submodule.smul_mem_iff _ (show (n : ℚ) ≠ 0 by positivity)).mp
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.span_subset_span ℤ ℚ s h

variable {ι : Type*} {a : ι → ℂ}

theorem mclass_mem_span_int (hx : x ≠ 0) (ha : ∀ i, a i ≠ 0) :
    mclass x ∈ Submodule.span ℤ (range fun i => mclass (a i)) ↔
      ∃ (v : ι →₀ ℤ) (c : qbar), x = (c : ℂ) * v.prod (fun i n => a i ^ n) := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine exists_congr fun v => ?_
  have h : (v.prod fun i n => a i ^ n) ≠ 0 :=
    Finsupp.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (ha _)
  rw [← mclass_eq_mul hx h, Finsupp.prod, mclass_prod (fun _ _ => zpow_ne_zero _ (ha _))]
  simp only [mclass_zpow, Finsupp.sum]
  exact eq_comm

theorem mclass_mem_span (hx : x ≠ 0) (ha : ∀ i, a i ≠ 0) :
    mclass x ∈ Submodule.span ℚ (range fun i => mclass (a i)) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ (v : ι →₀ ℤ) (c : qbar),
        x ^ n = (c : ℂ) * v.prod (fun i e => a i ^ e) := by
  rw [mem_span_rat_iff]
  simp_rw [← mclass_pow, mclass_mem_span_int (pow_ne_zero _ hx) ha]

namespace MClass

/-- Subgroup generated by algebraic units and the nonzero elements of s. -/
def generated (s : Set ℂ) : Subgroup ℂˣ :=
  algebraicUnits ⊔ Subgroup.closure {u | (u : ℂ) ∈ s}

theorem mem_generated_iff {s : Set ℂ} {u : ℂˣ} :
    u ∈ generated s ↔ mclass u ∈ Submodule.span ℤ (mclass '' s) := by
  constructor
  · let H := ((Submodule.span ℤ (mclass '' s)).toAddSubgroup.toSubgroup).comap hom
    suffices generated s ≤ H from fun h => this h
    refine sup_le (by rw [← ker_hom]; exact Subgroup.ker_le_comap hom _)
      ((Subgroup.closure_le _).mpr ?_)
    intro u hu
    exact Submodule.subset_span (mem_image_of_mem mclass (show (u : ℂ) ∈ s from hu))
  · let N := (AddSubgroup.toSubgroup.symm ((generated s).map hom)).toIntSubmodule
    have hN : Submodule.span ℤ (mclass '' s) ≤ N := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      by_cases h : x = 0
      · rw [h, mclass_zero]; exact N.zero_mem
      let v := Units.mk0 x h
      have hv : v ∈ generated s := Subgroup.mem_sup_right (Subgroup.subset_closure hx)
      exact ⟨v, hv, rfl⟩
    rw [← Subgroup.comap_map_eq_self (show hom.ker ≤ generated s by
      rw [ker_hom]; exact le_sup_left)]
    exact fun h => hN h

theorem mem_span_iff_pow_mem {s : Set ℂ} {u : ℂˣ} :
    mclass u ∈ Submodule.span ℚ (mclass '' s) ↔
      ∃ n : ℕ, 0 < n ∧ u ^ n ∈ generated s := by
  rw [mem_span_rat_iff]
  simp only [mem_generated_iff, Units.val_pow_eq_pow_val, mclass_pow]

end MClass

theorem linearIndependent_rat_iff_int {V : Type*} [AddCommGroup V] [Module ℚ V] {x : ι → V} :
    LinearIndependent ℚ x ↔ LinearIndependent ℤ x :=
  ⟨(·.restrict_scalars (by intro i j h; simpa using h)),
    (·.localization ℚ (nonZeroDivisors ℤ))⟩

theorem linearIndependent_mclass_iff (ha : ∀ i, a i ≠ 0) :
    LinearIndependent ℚ (fun i => mclass (a i)) ↔
      ∀ v : ι →₀ ℤ, v.prod (fun i n => a i ^ n) ∈ qbar → v = 0 := by
  rw [linearIndependent_rat_iff_int, linearIndependent_iff]
  refine forall_congr' fun v => ?_
  rw [← mclass_eq_zero, Finsupp.prod, mclass_prod (fun _ _ => zpow_ne_zero _ (ha _))]
  simp only [mclass_zpow]
  rfl

theorem linearIndependent_mclass_pair_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    LinearIndependent ℚ ![mclass x, mclass y] ↔
      ∀ n k : ℤ, x ^ n * y ^ k ∈ qbar → n = 0 ∧ k = 0 := by
  rw [linearIndependent_rat_iff_int, LinearIndependent.pair_iff]
  refine forall_congr' fun n => forall_congr' fun k => ?_
  rw [← mclass_eq_zero, mclass_mul (zpow_ne_zero _ hx) (zpow_ne_zero _ hy),
    mclass_zpow, mclass_zpow]

end OAI.NumberTheory.Transcendence.Exponential
