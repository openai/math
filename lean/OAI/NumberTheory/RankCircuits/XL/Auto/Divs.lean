module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The torsion coefficient module

`Divs p` models ℚp/ℤp as plain ℤp-module (no topology). We work with a
chosen model, to keep computations opaque.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- A model for ℚp/ℤp as module. -/
structure DivsModel (p : Primes) where
  carrier : Type
  [group : AddCommGroup carrier]
  [modl : Module ℤ_[p] carrier]
  reduce : ℚ_[p] →ₗ[ℤ_[p]] carrier
  ker : ∀ x, reduce x = 0 ↔ ∃ y : ℤ_[p], ↑y = x
  surj : Function.Surjective reduce

variable (p : Primes)

lemma divs_exists : Nonempty (DivsModel p) := by
  let U := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])
  refine ⟨{
    carrier := ℚ_[p] ⧸ U
    reduce := U.mkQ
    ker := fun x => ?_
    surj := U.mkQ_surjective
  }⟩
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Iff.rfl

def divsModel : DivsModel p := Classical.choice (divs_exists p)

/-- A copy of ℚp/ℤp. -/
def Divs := (divsModel p).carrier

namespace Divs

instance : AddCommGroup (Divs p) := (divsModel p).group
instance : Module ℤ_[p] (Divs p) := (divsModel p).modl

/-- Projection. -/
def reduce : ℚ_[p] →ₗ[ℤ_[p]] Divs p := (divsModel p).reduce

lemma reduce_surjective : Function.Surjective (reduce p) := (divsModel p).surj


lemma reduce_ker (x : ℚ_[p]) :
    reduce p x = 0 ↔ ∃ y : ℤ_[p], ↑y = x := (divsModel p).ker x

lemma reduce_zero_iff (x : ℚ_[p]) :
    reduce p x = 0 ↔ ‖x‖ ≤ 1 := by
  rw [reduce_ker]
  exact ⟨fun ⟨y,h⟩ => h ▸ y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

@[simp] lemma reduce_coe (a : ℤ_[p]) : reduce p a = 0 :=
  (reduce_ker p _).mpr ⟨a,rfl⟩

lemma smul_reduce (a : ℤ_[p]) (x : ℚ_[p]) :
    a • reduce p x = reduce p (↑a * x) :=
  (map_smul (reduce p) a x).symm

lemma divisible (a : ℤ_[p]) (ha : a ≠ 0) (x : Divs p) :
    ∃ y, a • y = x := by
  obtain ⟨x,rfl⟩ := reduce_surjective p x
  have h : (a : ℚ_[p]) ≠ 0 := by simpa
  exact ⟨reduce p ((a : ℚ_[p])⁻¹ * x), by rw [smul_reduce, mul_inv_cancel_left₀ h]⟩

lemma torsion (x : Divs p) : ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  obtain ⟨x,rfl⟩ := reduce_surjective p x
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt ‖x‖ hp
  use n
  rw [← map_nsmul, reduce_zero_iff, nsmul_eq_mul, Nat.cast_pow, norm_mul,
    norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
  exact h.le

variable (n : ℕ)

/-- Distinguished element of order p^n. -/
def coin : Divs p := reduce p ((p.val : ℚ_[p]) ^ n)⁻¹

lemma smul_coin_eq_zero (a : ℤ_[p]) :
    a • coin p n = 0 ↔ residue p n a = 0 := by
  rw [coin, smul_reduce, reduce_ker, residue_eq_zero_iff]
  simp_rw [dvd_def]
  apply exists_congr
  intro b
  rw [← div_eq_mul_inv, eq_div_iff (by simp [p.property.ne_zero]), mul_comm]
  rw [← PadicInt.coe_natCast, ← PadicInt.coe_pow, ← PadicInt.coe_mul]
  exact ⟨fun e => PadicInt.ext e.symm, fun e => by rw [← e]⟩

lemma smul_coin_eq (a b : ℤ_[p]) :
    a • coin p n = b • coin p n ↔ residue p n a = residue p n b := by
  rw [← sub_eq_zero, ← sub_smul, smul_coin_eq_zero, map_sub, sub_eq_zero]

/-- Inclusion of p^n-torsion via the distinguished generator. -/
def coins : ZMod (p.val ^ n) →+ Divs p where
  toFun a := (a.val : ℤ_[p]) • coin p n
  map_zero' := by simp
  map_add' a b := by
    rw [← add_smul, smul_coin_eq]
    simp

lemma coins_residue (a : ℤ_[p]) :
    coins p n (residue p n a) = a • coin p n :=
  (smul_coin_eq p n _ _).mpr (by simp)

lemma coins_eq (a : ZMod (p.val ^ n)) :
    coins p n a = a.val • coin p n := by
  change (a.val : ℤ_[p]) • coin p n = _
  rw [Nat.cast_smul_eq_nsmul]

@[simp] lemma coins_one : coins p n 1 = coin p n := by
  simpa using coins_residue p n 1

lemma smul_coins (a : ℤ_[p]) (b : ZMod (p.val ^ n)) :
    a • coins p n b = coins p n (residue p n a * b) := by
  obtain ⟨c,rfl⟩ := ZMod.ringHom_surjective (residue p n) b
  rw [← map_mul, coins_residue, coins_residue, mul_smul]

lemma coins_injective : Function.Injective (coins p n) := by
  intro a b h
  simpa using (smul_coin_eq p n _ _).mp (show
    (a.val : ℤ_[p]) • coin p n = (b.val : ℤ_[p]) • coin p n from h)

@[simp] lemma addOrderOf_coin : addOrderOf (coin p n) = p.val ^ n := by
  rw [← coins_one, addOrderOf_injective _ (coins_injective ..), ZMod.addOrderOf_one]

lemma exists_coins (x : Divs p) (h : (p.val ^ n : ℕ) • x = 0) :
    ∃ a, coins p n a = x := by
  obtain ⟨y,rfl⟩ := reduce_surjective p x
  rw [← map_nsmul, reduce_ker, nsmul_eq_mul, Nat.cast_pow] at h
  obtain ⟨a,ha⟩ := h
  refine ⟨residue p n a, ?_⟩
  rw [coins_residue, coin, smul_reduce, ha, mul_comm _ y,
    mul_inv_cancel_right₀ (by simp [p.property.ne_zero])]

lemma torsion_coins (a : ZMod (p.val ^ n)) :
    (p.val ^ n : ℕ) • coins p n a = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma finite_torsion :
    {x : Divs p | (p.val ^ n : ℕ) • x = 0}.Finite :=
  (Set.finite_range (coins p n)).subset fun x h => exists_coins p n x h

lemma coin_add (m : ℕ) :
    (p.val ^ m : ℕ) • coin p (n + m) = coin p n := by
  have h : (p.val : ℚ_[p]) ^ m ≠ 0 := by simp [p.property.ne_zero]
  rw [coin, ← map_nsmul, nsmul_eq_mul, Nat.cast_pow, pow_add, mul_inv_rev,
    mul_inv_cancel_left₀ h, coin]

lemma coin_succ : p.val • coin p (n + 1) = coin p n := by simpa using coin_add p n 1

@[simp] lemma coin_zero : coin p 0 = 0 := by simp [coin, reduce_zero_iff]

lemma coin_one_ne_zero : coin p 1 ≠ 0 := by
  intro h
  have := addOrderOf_coin p 1
  rw [h, addOrderOf_zero, pow_one] at this
  exact p.property.one_lt.ne this

instance : Nontrivial (Divs p) := ⟨_, _, coin_one_ne_zero p⟩

end Divs

end OAI.NumberTheory.RankCircuits.XL.Auto
