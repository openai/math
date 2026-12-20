module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.AddChar

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Biadditive map into the multiplicative group. -/
structure Bichar (A M : Type*) [AddCommGroup A] [CommGroupWithZero M] where
  toFun : A → A → M
  nz : ∀ x y, toFun x y ≠ 0
  left : ∀ x y z, toFun (x+y) z = toFun x z * toFun y z
  right : ∀ x y z, toFun x (y+z) = toFun x y * toFun x z

namespace Bichar

variable {A M : Type*} [AddCommGroup A] [CommGroupWithZero M] (B : Bichar A M)

instance : FunLike (Bichar A M) A (A → M) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[simp] lemma ne_zero (x y) : B x y ≠ 0 := B.nz x y

lemma add_left (x y z) : B (x+y) z = B x z * B y z := B.left ..
lemma add_right (x y z) : B x (y+z) = B x y * B x z := B.right ..

@[simp] lemma zero_left (x) : B 0 x = 1 := by
  apply mul_right_cancel₀ (B.ne_zero 0 x)
  rw [← add_left, add_zero, one_mul]

@[simp] lemma zero_right (x) : B x 0 = 1 := by
  apply mul_right_cancel₀ (B.ne_zero x 0)
  rw [← add_right, add_zero, one_mul]

def row (x : A) : AddChar A M := ⟨B x, B.zero_right x, B.add_right x⟩
def col (y : A) : AddChar A M := ⟨fun x ↦ B x y, B.zero_left y, fun _ _ ↦ B.add_left ..⟩

lemma neg_left (x y) : B (-x) y = (B x y)⁻¹ :=
  (B.col y).map_neg_eq_inv x

lemma nsmul_left (n : ℕ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_nsmul_eq_pow n x

lemma zsmul_left (n : ℤ) (x y) : B (n • x) y = B x y ^ n :=
  (B.col y).map_zsmul_eq_zpow n x

lemma sub_left (x z y) : B (x-z) y = B x y / B z y := by
  rw [sub_eq_add_neg, add_left, neg_left, div_eq_mul_inv]

lemma sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B (∑ i ∈ s, f i) y = ∏ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_left, ih]

lemma neg_right (y x) : B y (-x) = (B y x)⁻¹ :=
  (B.row y).map_neg_eq_inv x

lemma nsmul_right (n : ℕ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_nsmul_eq_pow n x

lemma zsmul_right (n : ℤ) (y x) : B y (n • x) = B y x ^ n :=
  (B.row y).map_zsmul_eq_zpow n x

lemma sub_right (y x z) : B y (x-z) = B y x / B y z := by
  rw [sub_eq_add_neg, add_right, neg_right, div_eq_mul_inv]

lemma sum_right {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    B y (∑ i ∈ s, f i) = ∏ i ∈ s, B y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.prod_insert h, add_right, ih]

/-- Perfect alternating pairing. -/
structure Perfect : Prop where
  self : ∀ x, B x x = 1
  detect : ∀ x, (∀ y, B x y = 1) → x = 0

lemma swap_of_alternating (h : ∀ x, B x x = 1) (x y) : B x y = (B y x)⁻¹ := by
  apply mul_right_cancel₀ (B.ne_zero y x)
  rw [inv_mul_cancel₀ (B.ne_zero y x)]
  have a := h (x+y)
  rw [add_left, add_right, add_right, h x, h y, one_mul, mul_one] at a
  exact a

variable {B}

lemma Perfect.swap (h : B.Perfect) (x y) : B x y = (B y x)⁻¹ :=
  B.swap_of_alternating h.self x y

lemma Perfect.detect' (h : B.Perfect) (y) (hy : ∀ x, B x y = 1) : y = 0 :=
  h.detect y fun x ↦ by rw [h.swap, hy, inv_one]

variable (B) (ι : Type*) [Fintype ι]

def pi : Bichar (ι → A) M where
  toFun x y := ∏ i, B (x i) (y i)
  nz _ _ := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ B.ne_zero _ _
  left x y z := by simp only [Pi.add_apply, add_left, Finset.prod_mul_distrib]
  right x y z := by simp only [Pi.add_apply, add_right, Finset.prod_mul_distrib]

variable {B}

lemma Perfect.pi (h : B.Perfect) : (B.pi ι).Perfect where
  self x := Finset.prod_eq_one fun _ _ ↦ h.self _
  detect x hx := by
    classical
    funext i
    refine h.detect _ fun y ↦ ?_
    have a := hx fun j ↦ if j = i then y else 0
    change ∏ j, B (x j) (if j = i then y else 0) = 1 at a
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)] at a
    · simpa using a
    · intro j _ hji; simp [hji]

lemma pi_apply (B : Bichar A M) (x y : ι → A) :
    B.pi ι x y = ∏ i, B (x i) (y i) := rfl

section

variable {K : Type*} [Field K] {C : Bichar A K} [Fintype A] [DecidableEq A]

lemma Perfect.sum_row (h : C.Perfect) (x) :
    ∑ y, C x y = if x = 0 then (Fintype.card A : K) else 0 := by
  classical
  split
  · subst x; simp
  · rename_i hx
    change ∑ y, C.row x y = 0
    rw [AddChar.sum_eq_ite, ite_eq_right]
    exact fun e ↦ hx <| h.detect x fun y ↦ DFunLike.congr_fun e y

lemma Perfect.sum_col (h : C.Perfect) (y) :
    ∑ x, C x y = if y = 0 then (Fintype.card A : K) else 0 := by
  have a (x) : C x y = C (-y) x := by rw [neg_left, h.swap]
  simp_rw [a]
  rw [h.sum_row]
  simp

lemma Perfect.orthogonal (h : C.Perfect) (x y) :
    ∑ t, C x t * C t y = if x = y then (Fintype.card A : K) else 0 := by
  have a (t) : C x t * C t y = C (x-y) t := by rw [sub_left, h.swap t, div_eq_mul_inv]
  simp_rw [a]
  rw [h.sum_row]
  simp [sub_eq_zero]

end

lemma congr_swap_of_alternating (ha : ∀ x, B x x = 1) (x y) : B y x * B x y = 1 := by
  rw [B.swap_of_alternating ha y x, inv_mul_cancel₀ (B.ne_zero x y)]

end Bichar

end OAI.NumberTheory.RankCircuits.EC

register_simp_attr expand_bichar
