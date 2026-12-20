module
public import Mathlib.Algebra.Order.Field.Subfield
public import OAI.NumberTheory.RankCircuits.NSA.Coefficient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth

/-!
# Residue at a scale

Realized as a subfield of hyperreals (the inclusion
does not preserve legality!). For any moderate hyperreal, its
`res` is the unique element of this subfield near that input.

-/

namespace Scale

def R (G : Scale) := ↥G.coefficient

variable {G : Scale}

instance : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)
instance : Inhabited G.R := ⟨0⟩

/-- A value of the residue field, considered as a hyperreal.
Not legal in families. -/
@[coe] def R.val (x : G.R) : ℝˢ := Subtype.val x
instance : CoeHTCT G.R ℝˢ := ⟨R.val⟩

theorem R.val_injective : Function.Injective (val : G.R → _) :=
  fun _ _ => Subtype.ext

@[trop_trigger R.val] theorem R.mod (x : G.R) : G.Mod x := mod_mem x.property

variable {x y : ℝˢ}

open Classical in
/-- Residue of a moderate element, junk (0) for nonmoderate. -/
def res (G : Scale) (x : ℝˢ) : G.R :=
  if h : G.Mod x then ⟨_,(coefficient_surj h).choose_spec.1⟩ else 0

namespace R

@[simp, norm_cast] theorem val_zero :
    (0 : G.R).val = 0 := rfl
@[simp, norm_cast] theorem val_one :
    (1 : G.R).val = 1 := rfl
@[simp, norm_cast] theorem val_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : G.R).val = ofNat(n) := rfl
@[simp, norm_cast] theorem val_natCast (n : ℕ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_intCast (n : ℤ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_ratCast (n : ℚ) :
    (↑n : G.R).val = ↑n := rfl
@[simp, norm_cast] theorem val_add (x y : G.R) :
    (x+y : G.R).val = x.val+y.val := rfl
@[simp, norm_cast] theorem val_mul (x y : G.R) :
    (x*y : G.R).val = x.val*y.val := rfl
@[simp, norm_cast] theorem val_sub (x y : G.R) :
    (x-y : G.R).val = x.val-y.val := rfl
@[simp, norm_cast] theorem val_div (x y : G.R) :
    (x/y : G.R).val = x.val/y.val := rfl
@[simp, norm_cast] theorem val_neg (x : G.R) :
    (-x : G.R).val = -x.val := rfl
@[simp, norm_cast] theorem val_inv (x : G.R) :
    (x⁻¹ : G.R).val = x.val⁻¹ := rfl
@[simp, norm_cast] theorem val_pow (x : G.R) (n : ℕ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp, norm_cast] theorem val_zpow (x : G.R) (n : ℤ) :
    (x^n : G.R).val = x.val^n := rfl
@[simp, norm_cast] theorem val_max (x y : G.R) :
    (max x y : G.R).val = max x.val y.val := rfl
@[simp, norm_cast] theorem val_min (x y : G.R) :
    (min x y : G.R).val = min x.val y.val := rfl
@[simp, norm_cast] theorem val_abs (x : G.R) :
    (|x| : G.R).val = |x.val| := rfl

@[simp, norm_cast] theorem val_eq {x y : G.R} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff
@[simp, norm_cast] theorem val_le {x y : G.R} : x.val ≤ y.val ↔ x ≤ y := .rfl
@[simp, norm_cast] theorem val_lt {x y : G.R} : x.val < y.val ↔ x < y := .rfl

theorem gap (x y : G.R) :
    x.val ≠ y.val → ¬ G.Tiny (x.val-y.val) :=
  fun h => nontiny_mem (x-y).property (sub_ne_zero.mpr h)

theorem eq_iff {x y : G.R} : x = y ↔ x.val =ₐ[G.v] y.val := by
  rw [← val_eq]
  trop [gap x y]
theorem le_iff {x y : G.R} : x ≤ y ↔ x.val ≤ₐ[G.v] y.val := by
  rw [← val_le]
  trop [gap x y]
theorem lt_iff {x y : G.R} : x < y ↔ ¬ y.val ≤ₐ[G.v] x.val := by
  rw [← le_iff, not_le]

end R

@[trop_trigger R.val]
theorem res_approx (hx : G.Mod x) : x =ₐ[G.v] (G.res x).val := by
  rw [res, dite_eq_left hx]
  exact (coefficient_surj hx).choose_spec.2

@[simp] theorem res_val (x : G.R) : G.res x = x :=
  R.eq_iff.mpr (res_approx x.mod).symm

def ofReal (G : Scale) (x : ℝ) : G.R := ⟨std x, G.std_mem x⟩
@[simp, trop_trigger R.val] theorem val_ofReal (x : ℝ) :
    (G.ofReal x).val = std x := rfl
@[simp] theorem res_std (x : ℝ) : G.res (std x) = G.ofReal x := res_val (G.ofReal x)


@[simp] theorem res_zero : G.res 0 = 0 := res_val (0 : G.R)
@[simp] theorem res_one : G.res 1 = 1 := res_val (1 : G.R)
@[simp] theorem res_natCast (n : ℕ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_intCast (n : ℤ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ratCast (n : ℚ) : G.res n = n := res_val (n : G.R)
@[simp] theorem res_ofNat (n : ℕ) [n.AtLeastTwo] :
    G.res (ofNat(n)) = ofNat(n) := res_val (ofNat(n) : G.R)

theorem res_eq_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x = G.res y ↔ x =ₐ[G.v] y := by rw [R.eq_iff]; trop
theorem res_le_iff (hx : G.Mod x) (hy : G.Mod y) :
    G.res x ≤ G.res y ↔ x ≤ₐ[G.v] y := by rw [R.le_iff]; trop

theorem res_eq {z : G.R} (h : x =ₐ[G.v] z.val) : G.res x = z := by
  rw [R.eq_iff]; trop

theorem res_of_not_mod (h : ¬ G.Mod x) : G.res x = 0 := dite_eq_right h

theorem res_neg (x : ℝˢ) : G.res (-x) = -G.res x := by
  by_cases h : G.Mod x
  · apply res_eq; rw [R.val_neg]; trop
  · rw [res_of_not_mod h, res_of_not_mod (by trop),neg_zero]


theorem res_add (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x+y) = (G.res x)+(G.res y) := by
  apply res_eq; rw [R.val_add]; trop

theorem res_sub (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x-y) = (G.res x)-(G.res y) := by
  apply res_eq; rw [R.val_sub]; trop

theorem res_max (hx : G.Mod x) (hy : G.Mod y) :
    G.res (max x y) = max (G.res x) (G.res y) := by
  apply res_eq; rw [R.val_max]; trop

theorem res_min (hx : G.Mod x) (hy : G.Mod y) :
    G.res (min x y) = min (G.res x) (G.res y) := by
  apply res_eq; rw [R.val_min]; trop

theorem res_abs (hx : G.Mod x) : G.res |x| = |G.res x| := by
  apply res_eq; rw [R.val_abs]; trop

theorem res_mul (hx : G.Mod x) (hy : G.Mod y) :
    G.res (x*y) = G.res x * G.res y := by
  apply res_eq
  rw [R.val_mul]
  exact (res_approx hx).mul (res_approx hy) hx hy

theorem res_pow (hx : G.Mod x) (n : ℕ) :
    G.res (x^n) = G.res x ^ n := by
  apply res_eq
  rw [R.val_pow]
  exact (res_approx hx).pow hx n

-- Inversion works even for nonmoderate (junk maps to 0), but
-- most useful on nontiny.
theorem res_inv (hx : G.Mod x) (h : ¬ G.Tiny x) :
    G.res x⁻¹ = (G.res x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← res_mul (by trop) hx, inv_mul_cancel₀ (by trop), res_one]

theorem res_div (hx : G.Mod x) (hy : G.Mod y) (h : ¬ G.Tiny y) :
    G.res (x/y) = G.res x / G.res y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx (by trop), res_inv hy h]

end Scale
end OAI.NumberTheory.RankCircuits.NSA
