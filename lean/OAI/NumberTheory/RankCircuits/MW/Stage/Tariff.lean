module
public import OAI.NumberTheory.RankCircuits.Square.Fields
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Square
set_option autoImplicit false

@[internal] def tariffSpace (k : NF) : Obj := ★(Divisor k.K)
abbrev Tariff (k : NF) : Type := tariffSpace k

namespace Tariff
variable {k : NF}

instance : Zero (tariffSpace k) := ⟨★(0)⟩
instance : Add (tariffSpace k) := ⟨fun x y => ★(x+y)⟩
instance : Neg (tariffSpace k) := ⟨fun x => ★(-x)⟩
instance : Sub (tariffSpace k) := ⟨fun x y => ★(x-y)⟩
instance : LE (tariffSpace k) := ⟨fun x y => ★(x≤y)⟩
instance : LT (tariffSpace k) := ⟨fun x y => ★(x<y)⟩

instance : PartialOrder (tariffSpace k) where
  le_refl x := by standardize; exact le_rfl
  le_trans x y z := by standardize; exact le_trans
  lt_iff_le_not_ge x y := by standardize; exact lt_iff_le_not_ge
  le_antisymm x y := by standardize; exact le_antisymm

instance : AddCommGroup (tariffSpace k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by standardize; exact add_assoc ..
  zero_add x := by standardize; exact zero_add x
  add_zero x := by standardize; exact add_zero x
  add_comm x y := by standardize; exact add_comm ..
  neg_add_cancel x := by standardize; exact neg_add_cancel x
  sub_eq_add_neg x y := by standardize; exact sub_eq_add_neg ..

instance : IsOrderedAddMonoid (tariffSpace k) where
  add_le_add_left a b := by standardize; exact add_le_add_left

@[internal] def deg (D : Tariff k) : ℝˢ := ★(D.deg)
@[internal] def posD (D : Tariff k) : Tariff k := ★(D ⊔ 0)
@[internal] def prin (x : k.K) : Tariff k := ★(Divisor.prin x)
@[internal] def arch (r : ℝˢ) : Tariff k := ★(Divisor.arch r)
@[internal] def Cost (D : Tariff k) (x : k.K) := ★(D.Cost x)
@[internal] def Apart (D E : Tariff k) := ★(D ⊓ E ≤ 0)
@[internal] def logHt (x : k.K) : ℝˢ := ★(ht x)
@[internal] def hurdle (k : NF) : ℝˢ := ★(adelicCost k.K)

@[simp] theorem deg_zero : (0 : Tariff k).deg = 0 := by standardize; simp
@[simp] theorem deg_add (D E : Tariff k) : (D+E).deg = D.deg + E.deg := by standardize; simp
@[simp] theorem deg_neg (D : Tariff k) : (-D).deg = -D.deg := by standardize; simp
@[simp] theorem deg_sub (D E : Tariff k) : (D-E).deg = D.deg - E.deg := by standardize; simp
@[simp] theorem deg_arch (r : ℝˢ) : (arch r : Tariff k).deg = r := by standardize; simp
@[simp] theorem deg_prin (x : k.K) : (prin x).deg = 0 := by standardize; simp
@[simp] theorem arch_zero : (arch 0 : Tariff k) = 0 := by standardize; simp
@[simp] theorem arch_add (r s : ℝˢ) : (arch (r+s) : Tariff k) = arch r + arch s := by standardize; simp
@[simp] theorem arch_sub (r s : ℝˢ) : (arch (r-s) : Tariff k) = arch r - arch s := by standardize; simp
@[simp] theorem arch_neg (r : ℝˢ) : (arch (-r) : Tariff k) = -arch r := by standardize; simp

@[simp] theorem logHt_mul (x y : k.K) : logHt (x*y) ≤ logHt x + logHt y := by
  standardize; exact ht_mul_le _ _

@[simp] theorem logHt_inv (x : k.K) : logHt x⁻¹ = logHt x := by standardize; simp
@[simp] theorem logHt_one : logHt (1 : k.K) = 0 := by standardize; simp

theorem logHt_nn (x : k.K) : 0 ≤ logHt x := by
  standardize; exact ht_nonneg _

variable {D E : Tariff k} {x y : k.K}

theorem deg_mono (h : D ≤ E) : D.deg ≤ E.deg := by
  standardize with h; exact Divisor.deg_mono h

theorem deg_nn (h : 0 ≤ D) : 0 ≤ D.deg := by simpa using deg_mono h

theorem arch_mono {r s} (h : r ≤ s) : (arch r : Tariff k) ≤ arch s := by
  standardize with h; exact Divisor.arch_mono h

theorem arch_nn {r} (h : 0 ≤ r) : (0 : Tariff k) ≤ arch r := by
  simpa using arch_mono (k:=k) h

theorem le_posD (D : Tariff k) : D ≤ D.posD := by standardize; exact le_sup_left
theorem posD_nn (D : Tariff k) : 0 ≤ D.posD := by standardize; exact le_sup_right

theorem posD_le (h : D ≤ E) (h' : 0 ≤ E) : D.posD ≤ E := by
  standardize with h h'; exact sup_le h h'

theorem posD_eq (h : 0 ≤ D) : D.posD = D :=
  (posD_le le_rfl h).antisymm D.le_posD

theorem posD_neg (D : Tariff k) : (-D).posD = D.posD - D := by
  standardize
  ext; simp; grind

theorem cost_prin (x : k.K) : (prin x).Cost x := by standardize; exact Divisor.cost_prin _

theorem Cost.prin_le (h : D.Cost x) (n : x ≠ 0) : prin x ≤ D := by
  standardize with h n
  exact (Divisor.cost_iff n).mp h

theorem Cost.mono (h : D.Cost x) (e : D ≤ E) : E.Cost x := by
  standardize with h e; exact h.mono e

theorem Cost.mul (h : D.Cost x) (e : E.Cost y) : (D+E).Cost (x*y) := by
  standardize with h e; exact h.mul e

theorem Cost.deg_nn (h : D.Cost x) (n : x ≠ 0) : 0 ≤ D.deg := by
  simpa using deg_mono (h.prin_le n)

theorem Cost.ht (h : D.Cost x) : logHt x ≤ D.posD.deg := by
  standardize with h
  exact (h.mono le_sup_left).ht_le le_sup_right

theorem cost_one : (0 : Tariff k).Cost 1 := by
  standardize
  simpa using Divisor.cost_prin (1 : k.K)

@[simp] theorem prin_one : prin (1 : k.K) = 0 := by standardize; simp
@[simp] theorem prin_inv : prin x⁻¹ = -prin x := by standardize; simp

theorem cost_arch {r} : (arch r).Cost x ↔ NF.Whole x ∧ (0 ≤ r → NF.home x ≤ r) ∧ (x ≠ 0 → 0 ≤ r) := by
  constructor
  · intro h
    refine ⟨?_,?_,fun n => by simpa using h.deg_nn n⟩
    · standardize with h; exact (Divisor.cost_arch.mp h).1
    · standardize with h; exact fun hr => house_le.mpr ⟨hr,(Divisor.cost_arch.mp h).2⟩
  · standardize
    rintro ⟨i,e,n⟩
    by_cases h : x = 0
    · simp [h]
    exact Divisor.cost_arch.mpr ⟨i,(house_le.mp (e (n h))).2⟩

theorem small [PlaceAPI] (D : Tariff k) (h : hurdle k ≤ D.deg) : ∃ x ≠ 0, D.Cost x := by
  standardize with h
  exact D.small h

end Tariff
end OAI.NumberTheory.RankCircuits.MW
