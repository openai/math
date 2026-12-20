module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import OAI.RingTheory.LogValuation.Basic

/-!
# Laurent monomials representing values

A `ToricBasis` is a tuple whose values form an integral basis of the value group.
Each nonzero element `x` determines a Laurent monomial in the tuple with the same
value. Dividing `x` by this monomial gives a unit of the valuation ring.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.LogValuation

variable {K Γ ι : Type*} [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [Fintype ι]

/-- A tuple realizing a basis of the value group. -/
structure ToricBasis (m : LogValuation K Γ) (t : ι → K) : Prop where
  ne_zero (i : ι) : t i ≠ 0
  represents (x : K) :
    ∃! a : ι → ℤ, (∑ i, a i • m.value (t i)) = m.value x

namespace ToricBasis

variable {m : LogValuation K Γ} {t : ι → K} (T : ToricBasis m t)
variable {x y : K}

/-- Integer coordinates of the value. -/
def exponent (x : K) : ι → ℤ := (T.represents x).exists.choose

theorem exponent_spec (x : K) : (∑ i, T.exponent x i • m.value (t i)) = m.value x :=
  (T.represents x).exists.choose_spec

theorem exponent_eq {a : ι → ℤ} (h : (∑ i, a i • m.value (t i)) = m.value x) :
    T.exponent x = a :=
  (T.represents x).unique (T.exponent_spec x) h

theorem exponent_congr (h : m x = m y) : T.exponent x = T.exponent y :=
  T.exponent_eq ((T.exponent_spec y).trans (LogValuation.value_eq_of_eq h.symm))

theorem exponent_zero : T.exponent 0 = 0 := T.exponent_eq (by simp)
theorem exponent_one : T.exponent 1 = 0 := T.exponent_eq (by simp)

theorem exponent_mul (hx : x ≠ 0) (hy : y ≠ 0) : T.exponent (x * y) = T.exponent x + T.exponent y :=
  T.exponent_eq (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib,
    T.exponent_spec, m.value_mul hx hy])

theorem exponent_pow (x : K) (n : ℕ) : T.exponent (x ^ n) = n • T.exponent x := by
  apply T.exponent_eq
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, T.exponent_spec, m.value_pow]

private theorem value_prod_zpow (m : LogValuation K Γ) (ht : ∀ i, t i ≠ 0) (a : ι → ℤ) :
    m.value (∏ i, t i ^ a i) = ∑ i, a i • m.value (t i) := by
  rw [m.value_prod (fun i _ => zpow_ne_zero _ (ht i))]
  simp only [m.value_zpow]

theorem exponent_monomial (a : ι → ℕ) :
    T.exponent (∏ i, t i ^ a i) = fun i => (a i : ℤ) := by
  apply T.exponent_eq
  simpa only [zpow_natCast] using (value_prod_zpow m T.ne_zero fun i => a i).symm

/-- `monomial x` is a Laurent monomial of the same value as `x` (and `1` if `x=0`). -/
def monomial (x : K) : K := ∏ i, t i ^ T.exponent x i

theorem monomial_ne_zero (x : K) : T.monomial x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (T.ne_zero i)

theorem monomial_zero : T.monomial 0 = 1 := by simp [monomial, T.exponent_zero]
theorem monomial_one : T.monomial 1 = 1 := by simp [monomial, T.exponent_one]

theorem monomial_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    T.monomial (x * y) = T.monomial x * T.monomial y := by
  unfold monomial
  rw [T.exponent_mul hx hy, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (T.ne_zero i) _ _

theorem monomial_congr (h : m x = m y) : T.monomial x = T.monomial y := by
  unfold monomial
  rw [T.exponent_congr h]

theorem value_monomial (x : K) : m.value (T.monomial x) = m.value x :=
  (value_prod_zpow m T.ne_zero _).trans (T.exponent_spec x)

theorem val_monomial (hx : x ≠ 0) : m (T.monomial x) = m x := by
  rw [m.eq_value (T.monomial_ne_zero x), m.eq_value hx, T.value_monomial]

theorem monomial_monomial (x : K) : T.monomial (T.monomial x) = T.monomial x := by
  by_cases hx : x = 0
  · rw [hx, T.monomial_zero, T.monomial_one]
  exact T.monomial_congr (T.val_monomial hx)

theorem monomial_of_val (hx : m x = 0) : T.monomial x = 1 :=
  (T.monomial_congr (hx.trans m.map_one.symm)).trans T.monomial_one

theorem val_div_monomial (hx : x ≠ 0) : m (x / T.monomial x) = 0 := by
  rw [m.eq_value (div_ne_zero hx (T.monomial_ne_zero x)),
    m.value_div hx (T.monomial_ne_zero x), T.value_monomial, sub_self, WithBot.coe_zero]

variable {k : Type*} [Field k] [Algebra k K] {B : Subalgebra k K}

private theorem zpow_mem' {x : K} (hx : x ∈ B) (hx' : x⁻¹ ∈ B) (n : ℤ) : x ^ n ∈ B := by
  cases n with
  | ofNat n =>
    simpa using B.pow_mem hx n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact B.pow_mem hx' _

theorem monomial_mem (ht : ∀ i, t i ∈ B) (ht' : ∀ i, (t i)⁻¹ ∈ B) (x : K) :
    T.monomial x ∈ B :=
  B.prod_mem fun i _ => zpow_mem' (ht i) (ht' i) _

theorem inv_monomial_mem (ht : ∀ i, t i ∈ B) (ht' : ∀ i, (t i)⁻¹ ∈ B) (x : K) :
    (T.monomial x)⁻¹ ∈ B := by
  rw [monomial, ← Finset.prod_inv_distrib]
  refine B.prod_mem fun i _ => ?_
  rw [← zpow_neg]
  exact zpow_mem' (ht i) (ht' i) _

/-- Any realization of an integral basis is a toric basis. -/
theorem of_basis {G : Submodule ℤ Γ} (b : Module.Basis ι ℤ G)
    (hG : ∀ x, m.value x ∈ G) (hb : ∀ i, m (t i) = ↑(b i : Γ)) : ToricBasis m t where
  ne_zero i := m.ne_bot_iff.mp (by rw [hb]; exact WithBot.coe_ne_bot)
  represents x := by
    let g : G := ⟨m.value x, hG x⟩
    have h (a : ι → ℤ) : (∑ i, a i • m.value (t i)) = G.subtype (b.equivFun.symm a) := by
      simp only [b.equivFun_symm_apply, map_sum, map_zsmul, m.value_eq (hb _),
        Submodule.subtype_apply]
    refine ⟨b.equivFun g, ?_, fun a ha => ?_⟩
    · dsimp only
      rw [h, LinearEquiv.symm_apply_apply]
      rfl
    · apply b.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext ((h a).symm.trans ha)

end ToricBasis

end OAI.RingTheory.LogValuation

end
