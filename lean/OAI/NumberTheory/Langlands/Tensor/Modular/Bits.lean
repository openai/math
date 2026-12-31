module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Defs
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # Arithmetic of bits and errors -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {K : Type} [Field K] {x y : K} {b c : ℝ}

theorem arch_rat (q : ℚ) (b : ℝ) :
    Arch q b ↔ |(q : ℝ)| ≤ (2 : ℝ) ^ b := by
  constructor
  · intro h; simpa using h (Rat.castHom ℂ)
  · intro h σ
    have he : σ q = (q : ℂ) := by simp
    rwa [he, Complex.norm_ratCast]

theorem denom_rat (q : ℚ) (b : ℝ) :
    Denom q b ↔ ∃ z : ℤ, z = 2 ^ ⌊b⌋ * q :=
  IsIntegrallyClosed.isIntegral_iff

theorem denom_zero_cost : Denom x 0 ↔ IsIntegral ℤ x := by simp [Denom]

theorem Denom.zero : Denom (0 : K) b := by
  rw [Denom, mul_zero]
  exact isIntegral_zero

theorem Arch.zero : Arch (0 : K) b := by
  intro σ; rw [map_zero, norm_zero]; positivity

theorem Bits.zero : Bits (0 : K) b := ⟨.zero, .zero⟩

theorem Bits.one : Bits (1 : K) 0 :=
  ⟨denom_zero_cost.mpr isIntegral_one, fun _ => by simp⟩

theorem Denom.neg (h : Denom x b) : Denom (-x) b := by
  rw [Denom, mul_neg]
  exact IsIntegral.neg h

theorem Arch.neg (h : Arch x b) : Arch (-x) b := by
  intro σ; simpa using h σ

theorem Bits.neg (h : Bits x b) : Bits (-x) b :=
  ⟨h.denom.neg, h.arch.neg⟩

theorem Denom.add (h : Denom x b) (k : Denom y b) : Denom (x+y) b := by
  rw [Denom, mul_add]
  exact IsIntegral.add h k

theorem Denom.sub (h : Denom x b) (k : Denom y b) : Denom (x-y) b := by
  rw [sub_eq_add_neg]; exact h.add k.neg

variable {d : ℝ}

theorem Arch.add' (h : Arch x b) (k : Arch y c)
    (le : (2 : ℝ)^b + 2^c ≤ 2^d) :
    Arch (x+y) d := by
  intro σ
  rw [map_add]
  exact (norm_add_le ..).trans ((add_le_add (h σ) (k σ)).trans le)

theorem Arch.add (h : Arch x b) (k : Arch y b) : Arch (x+y) (b+1) :=
  h.add' k <| by rw [Real.rpow_add (by norm_num), Real.rpow_one]; linarith

theorem Arch.sub (h : Arch x b) (k : Arch y b) : Arch (x-y) (b+1) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Arch.mono (h : Arch x b) (le : b ≤ c) : Arch x c :=
  fun σ => (h σ).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) le)

theorem Arch.mul (h : Arch x b) (k : Arch y c) : Arch (x*y) (b+c) := by
  intro σ
  rw [map_mul, norm_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul (h σ) (k σ) (by positivity) (by positivity)

section
variable [CharZero K]

theorem Denom.of_integral {d : ℤ} (h : IsIntegral ℤ (2^d * x))
    (le : (d : ℝ) ≤ b) : Denom x b := by
  have hi : d ≤ ⌊b⌋ := Int.le_floor.mpr le
  let k := (⌊b⌋ - d).toNat
  have e : ⌊b⌋ = k + d := by dsimp [k]; omega
  rw [Denom, e, zpow_add₀ (by norm_num), zpow_natCast, mul_assoc]
  apply IsIntegral.mul _ h
  apply IsIntegral.pow
  rw [show (2 : K) = 1 + 1 by norm_num]
  exact isIntegral_one.add isIntegral_one

theorem Denom.mono (h : Denom x b) (le : b ≤ c) : Denom x c :=
  Denom.of_integral h ((Int.floor_le b).trans le)

theorem Denom.mul (h : Denom x b) (k : Denom y c) : Denom (x*y) (b+c) := by
  apply Denom.of_integral (d := ⌊b⌋ + ⌊c⌋)
  · rw [zpow_add₀ (by norm_num), mul_mul_mul_comm]
    exact IsIntegral.mul h k
  · rw [Int.cast_add]; exact add_le_add (Int.floor_le _) (Int.floor_le _)

theorem Bits.mono (h : Bits x b) (le : b ≤ c) : Bits x c :=
  ⟨h.denom.mono le, h.arch.mono le⟩

theorem Bits.add (h : Bits x b) (k : Bits y b) : Bits (x+y) (b+1) :=
  ⟨(h.denom.add k.denom).mono (by linarith), h.arch.add k.arch⟩

theorem Bits.mul (h : Bits x b) (k : Bits y c) : Bits (x*y) (b+c) :=
  ⟨h.denom.mul k.denom, h.arch.mul k.arch⟩

theorem Bits.sub (h : Bits x b) (k : Bits y b) : Bits (x-y) (b+1) := by
  rw [sub_eq_add_neg]; exact h.add k.neg
end

theorem Denom.error (h : Denom x b) : Error x b :=
  ⟨x, h, sub_self x ▸ Arch.zero⟩

theorem Arch.error (h : Arch x b) : Error x b :=
  ⟨0, .zero, by rwa [sub_zero]⟩

theorem Error.zero : Error (0 : K) b := Arch.zero.error

theorem Error.neg (h : Error x b) : Error (-x) b := by
  obtain ⟨z, hz, ha⟩ := h
  exact ⟨-z, hz.neg, by rw [show -x - -z = -(x-z) by ring]; exact ha.neg⟩

section
variable [CharZero K]

theorem Error.mono (h : Error x b) (le : b ≤ c) : Error x c := by
  obtain ⟨z, hz, ha⟩ := h
  exact ⟨z, hz.mono le, ha.mono le⟩

theorem Error.add (h : Error x b) (k : Error y b) : Error (x+y) (b+1) := by
  obtain ⟨u, hu, ha⟩ := h
  obtain ⟨v, hv, hb⟩ := k
  refine ⟨u + v, (hu.add hv).mono (by linarith), ?_⟩
  rw [add_sub_add_comm]
  exact ha.add hb

theorem Error.sub (h : Error x b) (k : Error y b) : Error (x-y) (b+1) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Error.mul (h : Error x b) (k : Bits y c) : Error (x*y) (b+c) := by
  obtain ⟨u, hu, ha⟩ := h
  exact ⟨u*y, hu.mul k.denom, by rw [← sub_mul]; exact ha.mul k.arch⟩

theorem Bits.mul_error (h : Bits x b) (k : Error y c) : Error (x*y) (b+c) := by
  rw [mul_comm, add_comm]; exact k.mul h
end

variable {ι : Type*} {s : Finset ι} {f : ι → K} {cost : ι → ℝ}

theorem Denom.sum (h : ∀ i ∈ s, Denom (f i) b) :
    Denom (∑ i ∈ s, f i) b :=
  Finset.sum_induction f (Denom · b) (fun _ _ => Denom.add) .zero h

theorem Arch.sum (h : ∀ i ∈ s, Arch (f i) (cost i))
    (le : (∑ i ∈ s, (2 : ℝ) ^ cost i) ≤ 2^b) :
    Arch (∑ i ∈ s, f i) b := by
  intro σ
  rw [map_sum]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun i hi => h i hi σ).trans le)

theorem cost_le_total {i : ι} (hi : i ∈ s)
    (le : (∑ j ∈ s, (2 : ℝ) ^ cost j) ≤ 2^b) : cost i ≤ b := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  exact (Finset.single_le_sum (f := fun j => (2 : ℝ)^cost j) (fun _ _ => by positivity) hi).trans le

theorem Bits.sum [CharZero K] (h : ∀ i ∈ s, Bits (f i) (cost i))
    (le : (∑ i ∈ s, (2 : ℝ) ^ cost i) ≤ 2^b) :
    Bits (∑ i ∈ s, f i) b :=
  ⟨.sum fun i hi => (h i hi).denom.mono (cost_le_total hi le),
    .sum (fun i hi => (h i hi).arch) le⟩

theorem Error.sum [CharZero K] (h : ∀ i ∈ s, Error (f i) (cost i))
    (le : (∑ i ∈ s, (2 : ℝ) ^ cost i) ≤ 2^b) :
    Error (∑ i ∈ s, f i) b := by
  unfold Error at h
  choose! g hg ha using h
  refine ⟨_, Denom.sum fun i hi => (hg i hi).mono (cost_le_total hi le), ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Arch.sum ha le

theorem total_const_cost_le (h : (s.card : ℝ) ≤ (2 : ℝ) ^ c) (b : ℝ) :
    (∑ _i ∈ s, (2 : ℝ)^b) ≤ 2^(c+b) := by
  rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_add (by norm_num)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Denom.finsum [Finite ι] (h : ∀ i, Denom (f i) b) :
    Denom (∑ᶠ i, f i) b := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

theorem Arch.sum_const (h : ∀ i ∈ s, Arch (f i) b)
    (le : (s.card : ℝ) ≤ (2 : ℝ) ^ c) :
    Arch (∑ i ∈ s, f i) (c+b) :=
  .sum (cost := fun _ => b) h (total_const_cost_le le b)

theorem Arch.finsum_const [Finite ι] (h : ∀ i, Arch (f i) b)
    (le : (Nat.card ι : ℝ) ≤ (2 : ℝ) ^ c) :
    Arch (∑ᶠ i, f i) (c+b) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact .sum_const (fun i _ => h i) (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])

theorem Bits.sum_const [CharZero K] (h : ∀ i ∈ s, Bits (f i) b)
    (le : (s.card : ℝ) ≤ (2 : ℝ) ^ c) :
    Bits (∑ i ∈ s, f i) (c+b) :=
  .sum (cost := fun _ => b) h (total_const_cost_le le b)

theorem Bits.finsum_const [CharZero K] [Finite ι] (h : ∀ i, Bits (f i) b)
    (le : (Nat.card ι : ℝ) ≤ (2 : ℝ) ^ c) :
    Bits (∑ᶠ i, f i) (c+b) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact .sum_const (fun i _ => h i) (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])

theorem Error.sum_const [CharZero K] (h : ∀ i ∈ s, Error (f i) b)
    (le : (s.card : ℝ) ≤ (2 : ℝ) ^ c) :
    Error (∑ i ∈ s, f i) (c+b) :=
  .sum (cost := fun _ => b) h (total_const_cost_le le b)

theorem Error.finsum_const [CharZero K] [Finite ι] (h : ∀ i, Error (f i) b)
    (le : (Nat.card ι : ℝ) ≤ (2 : ℝ) ^ c) :
    Error (∑ᶠ i, f i) (c+b) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact .sum_const (fun i _ => h i) (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])

private theorem cost_prod {p : K → ℝ → Prop}
    (one : p 1 0) (mul : ∀ {x y b c}, p x b → p y c → p (x*y) (b+c))
    (h : ∀ i ∈ s, p (f i) (cost i)) :
    p (∏ i ∈ s, f i) (∑ i ∈ s, cost i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Arch.prod (h : ∀ i ∈ s, Arch (f i) (cost i)) :
    Arch (∏ i ∈ s, f i) (∑ i ∈ s, cost i) :=
  cost_prod (p := Arch) Bits.one.arch Arch.mul h

theorem Arch.prod_const (h : ∀ i ∈ s, Arch (f i) b) :
    Arch (∏ i ∈ s, f i) (s.card * b) := by
  simpa using Arch.prod (cost := fun _ => b) h

theorem Arch.finprod_const [Finite ι] (h : ∀ i, Arch (f i) b) :
    Arch (∏ᶠ i, f i) (Nat.card ι * b) := by
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact .prod_const fun i _ => h i

theorem Denom.prod [CharZero K] (h : ∀ i ∈ s, Denom (f i) (cost i)) :
    Denom (∏ i ∈ s, f i) (∑ i ∈ s, cost i) :=
  cost_prod (p := Denom) Bits.one.denom Denom.mul h

theorem Denom.prod_const [CharZero K] (h : ∀ i ∈ s, Denom (f i) b) :
    Denom (∏ i ∈ s, f i) (s.card * b) := by
  simpa using Denom.prod (cost := fun _ => b) h

theorem Denom.finprod_const [CharZero K] [Finite ι] (h : ∀ i, Denom (f i) b) :
    Denom (∏ᶠ i, f i) (Nat.card ι * b) := by
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact .prod_const fun i _ => h i

theorem Bits.prod [CharZero K] (h : ∀ i ∈ s, Bits (f i) (cost i)) :
    Bits (∏ i ∈ s, f i) (∑ i ∈ s, cost i) :=
  cost_prod (p := Bits) Bits.one Bits.mul h

theorem Bits.prod_const [CharZero K] (h : ∀ i ∈ s, Bits (f i) b) :
    Bits (∏ i ∈ s, f i) (s.card * b) := by
  simpa using Bits.prod (cost := fun _ => b) h

theorem Bits.finprod_const [CharZero K] [Finite ι] (h : ∀ i, Bits (f i) b) :
    Bits (∏ᶠ i, f i) (Nat.card ι * b) := by
  let := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact .prod_const fun i _ => h i

end OAI.NumberTheory.Langlands.Tensor.Modular
