module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.TimeDefs
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Time twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open HasTime

variable {G H : Type*} [Group G] [TopologicalSpace G] [HasTime G]
  [Group H] [TopologicalSpace H] [HasTime H]

namespace HasTime

@[simp] theorem expChar_apply (s : ℂ) (g : G) :
    expChar G s g = Complex.exp (s * time g) := rfl

@[simp] theorem expChar_zero : expChar G 0 = 1 :=
  ContinuousMonoidHom.ext fun g => by simp

theorem expChar_add (s t : ℂ) :
    expChar G (s + t) = expChar G s * expChar G t :=
  ContinuousMonoidHom.ext fun g => by simp [add_mul, Complex.exp_add]

theorem norm_expChar (s : ℂ) (g : G) :
    ‖expChar G s g‖ = Real.exp (s.re * time g) := by
  simp [Complex.norm_exp]

end HasTime

namespace Param

variable (P Q : Param G) (s t : ℂ)

/-- Twist by the character exponential in time. -/
def twist : Param G := line (expChar G s) * P

@[simp] theorem char_twist (g : G) :
    (P.twist s).char g = Complex.exp (s * time g) * P.char g := rfl

@[simp] theorem dim_twist : (P.twist s).dim = P.dim := by
  simp only [twist, dim_mul, dim_line, one_mul]

@[simp] theorem twist_zero : P.twist 0 = P := by
  rw [twist, expChar_zero, line_one, one_mul]

theorem twist_add : P.twist (s + t) = (P.twist s).twist t := by
  simp only [twist, expChar_add, line_mul, mul_assoc]
  exact mul_left_comm _ _ _

@[simp] theorem twist_twist : (P.twist s).twist t = P.twist (s + t) :=
  (P.twist_add s t).symm

@[simp] theorem zero_twist : (0 : Param G).twist s = 0 :=
  mul_zero _

@[simp] theorem add_twist : (P + Q).twist s = P.twist s + Q.twist s :=
  mul_add _ _ _

theorem one_twist : (1 : Param G).twist s = line (expChar G s) :=
  mul_one _

theorem twist_mul : P.twist s * Q = (P * Q).twist s :=
  mul_assoc _ _ _

theorem mul_twist : P * Q.twist s = (P * Q).twist s :=
  mul_left_comm _ _ _

theorem twist_mul_twist : P.twist s * Q.twist t = (P * Q).twist (s + t) := by
  rw [mul_twist, twist_mul, twist_twist]

/-- Twisting as additive equivalence. -/
def twistEquiv : Param G ≃+ Param G where
  toFun P := P.twist s
  invFun P := P.twist (-s)
  left_inv P := by simp
  right_inv P := by simp
  map_add' P Q := add_twist P Q s

@[simp] theorem twistEquiv_apply : twistEquiv s P = P.twist s := rfl

theorem twist_injective : Function.Injective (fun P : Param G => P.twist s) :=
  (twistEquiv s).injective

@[simp] theorem twist_inj : P.twist s = Q.twist s ↔ P = Q :=
  (twist_injective s).eq_iff

@[simp] theorem twist_eq_zero : P.twist s = 0 ↔ P = 0 :=
  (twistEquiv s).map_eq_zero_iff

@[simp] theorem sum_twist {ι : Type*} (a : Finset ι) (f : ι → Param G) :
    (∑ i ∈ a, f i).twist s = ∑ i ∈ a, (f i).twist s :=
  map_sum (twistEquiv s) f a

@[simp] theorem multiset_sum_twist (a : Multiset (Param G)) :
    a.sum.twist s = (a.map (·.twist s)).sum :=
  map_multiset_sum (twistEquiv s) a

@[simp] theorem nsmul_twist (n : ℕ) : (n • P).twist s = n • P.twist s :=
  map_nsmul (twistEquiv s) n P

@[simp] theorem dual_twist [ContinuousInv G] :
    (P.twist s).dual = P.dual.twist (-s) := by
  apply ext
  funext g
  simp only [char_twist, char_dual, time_inv, Complex.ofReal_neg, mul_neg, neg_mul]

theorem comp_twist (f : H →ₜ* G) (h : ∀ x, time (f x) = time x) :
    (P.twist s).comp f = (P.comp f).twist s := by
  apply ext
  funext x
  simp only [char_comp, char_twist, h]

theorem box_twist {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    (R : Param K) : (P.box R).twist s = (P.twist s).box R := by
  apply ext
  funext x
  simp only [char_box, char_twist]
  exact (mul_assoc _ _ _).symm

end Param
end OAI.NumberTheory.Langlands
