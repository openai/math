module

public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-! # Nonnegative additive functions on positive reals -/

public section
namespace OAI.NumberTheory.Langlands.PosReal

section
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  {f : PosReal → M} (hf : ∀ x, 0 ≤ f x) (ha : ∀ x y, f (x+y) = f x + f y)

include hf ha in
theorem monotone_of_additive : Monotone f := by
  intro x y h
  rcases h.eq_or_lt with rfl|hl
  · exact le_rfl
  let d : PosReal := ⟨y.val - x.val, sub_pos.mpr hl⟩
  rw [show y = x+d from Subtype.ext (add_sub_cancel ..).symm, ha]
  exact le_add_of_nonneg_right (hf d)

omit [PartialOrder M] [IsOrderedAddMonoid M] in
include ha in
private theorem multiples (x : PosReal) (n : ℕ) (hn : 0 < n) :
    f ⟨n*x.val, mul_pos (Nat.cast_pos.mpr hn) x.property⟩ = n • f x := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [succ_nsmul, ← ih, ← ha]
    congr 1
    exact Subtype.ext (by simp [add_mul])

end

theorem linear_of_additive (f : PosReal → ℝ) (hf : ∀ x, 0 ≤ f x)
    (ha : ∀ x y, f (x+y) = f x + f y) (x : PosReal) :
    f x = x.val * f 1 := by
  suffices h : ∀ x y : PosReal, y.val * f x ≤ x.val * f y by
    simpa using le_antisymm (h x 1) (h 1 x)
  intro x y
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt (y.val * f y / (y.val * f x - x.val * f y))
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at hn
  have hn0 : 0 < n :=
    Nat.cast_pos.mp (pos_of_mul_pos_left
      ((mul_nonneg y.property.le (hf y)).trans_lt hn) (sub_nonneg.mpr hc.le))
  let m := ⌈n*x.val / y.val⌉₊
  have hpos := div_pos (mul_pos (Nat.cast_pos.mpr hn0) x.property) y.property
  have hlo : (n:ℝ) * f x ≤ m * f y := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← multiples ha x n hn0,
      ← multiples ha y m (Nat.ceil_pos.mpr hpos)]
    exact monotone_of_additive hf ha ((div_le_iff₀ y.property).mp (Nat.le_ceil _))
  have hhi : ((m:ℝ)-1)*y.val ≤ n*x.val :=
    (le_div_iff₀ y.property).mp (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one hpos.le).le)
  linarith only [hn, mul_le_mul_of_nonneg_right hlo y.property.le,
    mul_le_mul_of_nonneg_right hhi (hf y)]

theorem linear_of_additive_ereal (f : PosReal → EReal) (hf : ∀ x, 0 ≤ f x)
    (ha : ∀ x y, f (x+y) = f x + f y) (x : PosReal) :
    f x = (x.val : EReal) * f 1 := by
  by_cases h : ∀ y, f y = ⊤
  · rw [h, h, EReal.mul_top_of_pos (EReal.coe_pos.mpr x.property)]
  obtain ⟨y,hy⟩ := not_forall.mp h
  have hb (t) : f t ≠ ⊥ := (lt_of_lt_of_le (by simp) (hf t)).ne'
  have ht (t : PosReal) : f t ≠ ⊤ := by
    obtain ⟨n,hn⟩ := exists_nat_gt (t.val/y.val)
    have hn0 := Nat.cast_pos.mp ((div_pos t.property y.property).trans hn)
    have le : f t ≤ n • f y := by
      rw [← multiples ha y n hn0]
      exact monotone_of_additive hf ha ((div_lt_iff₀ y.property).mp hn).le
    apply (le.trans_lt _).ne
    rw [← EReal.coe_toReal hy (hb y), ← EReal.coe_nsmul]
    exact EReal.coe_lt_top _
  let g t := (f t).toReal
  have hg t : (g t : EReal) = f t := EReal.coe_toReal (ht t) (hb t)
  rw [← hg, ← hg, ← EReal.coe_mul]
  congr 1
  apply linear_of_additive g (fun t => EReal.toReal_nonneg (hf t))
  intro s t
  apply EReal.coe_injective
  rw [EReal.coe_add, hg, hg, hg, ha]

theorem face {p : PosReal → Prop} (hp : ∀ a b, p (a+b) ↔ p a ∧ p b)
    {t} (ht : p t) (s) : p s := by
  by_contra hs
  have ub : BddAbove (Subtype.val '' {x | p x}) := by
    refine ⟨s.val, ?_⟩
    rintro _ ⟨x,(hx : p x),rfl⟩
    by_contra! h
    let d : PosReal := ⟨x.val - s.val, sub_pos.mpr h⟩
    rw [show x = s+d from Subtype.ext (add_sub_cancel ..).symm, hp] at hx
    exact hs hx.1
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_lt_csSup (s := Subtype.val '' {x | p x})
    ⟨_,t,ht,rfl⟩ (sub_lt_self _ t.property)
  exact (le_csSup ub ⟨x+t,(hp _ _).mpr ⟨hx,ht⟩,rfl⟩).not_gt (sub_lt_iff_lt_add.mp h)

end OAI.NumberTheory.Langlands.PosReal
