module

public import OAI.NumberTheory.Langlands.Param.Unitary
public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Semiring comparison for unitary parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (x y : Class G)

@[simp] theorem toParam_zero : (0 : Class G).toParam = 0 :=
  Param.ext (by simp)

@[simp] theorem toParam_one : (1 : Class G).toParam = 1 :=
  Param.ext (by simp)

@[simp] theorem toParam_add : (x + y).toParam = x.toParam + y.toParam :=
  Param.ext (by simp)

@[simp] theorem toParam_mul : (x * y).toParam = x.toParam * y.toParam :=
  Param.ext (by simp)

@[simp] theorem toParam_dual [ContinuousInv G] : x.dual.toParam = x.toParam.dual :=
  Param.ext (by funext; simp)

@[simp] theorem toParam_comp (f : H →ₜ* G) : (x.comp f).toParam = x.toParam.comp f :=
  Param.ext (by funext; simp)

@[simp] theorem toParam_line (χ : G →ₜ* ℂ) (h : ∀ g, ‖χ g‖ = 1) :
    (line χ h).toParam = Param.line χ :=
  Param.ext (by funext; simp)

variable (G) in
/-- Inclusion as a semiring homomorphism. -/
def toParamHom : Class G →+* Param G where
  toFun := toParam
  map_zero' := toParam_zero
  map_one' := toParam_one
  map_add' := toParam_add
  map_mul' := toParam_mul

@[simp] theorem toParamHom_apply : toParamHom G x = x.toParam := rfl

@[simp] theorem toParam_sum {ι : Type*} (s : Finset ι) (p : ι → Class G) :
    (∑ i ∈ s, p i).toParam = ∑ i ∈ s, (p i).toParam :=
  map_sum (toParamHom G) p s

@[simp] theorem toParam_multiset_sum (s : Multiset (Class G)) :
    s.sum.toParam = (s.map toParam).sum :=
  map_multiset_sum (toParamHom G) s

@[simp] theorem toParam_pow (n : ℕ) : (x ^ n).toParam = x.toParam ^ n :=
  map_pow (toParamHom G) x n

@[simp] theorem toParam_natCast (n : ℕ) : (n : Class G).toParam = n :=
  map_natCast (toParamHom G) n

@[simp] theorem toParam_nsmul (n : ℕ) : (n • x).toParam = n • x.toParam :=
  map_nsmul (toParamHom G) n x

@[simp] theorem homDim_toParam : x.toParam.homDim y.toParam = x.homDim y :=
  (x.rep_toParam.trans x.rep_iso).homDim (y.rep_toParam.trans y.rep_iso)

@[simp] theorem mult_toParam (u : UDual G) : u.toParam.mult x.toParam = x.mult u :=
  (u.simple_toParam.mult_eq_homDim _).trans (u.val.homDim_toParam x)

@[simp] theorem det_toParam : x.toParam.det = x.det :=
  (x.rep_toParam.trans x.rep_iso).det

@[simp] theorem roots_toParam : x.toParam.roots = x.roots :=
  x.toParam.roots_of_char x.toClass.out x.rep_iso.char

end OAI.NumberTheory.Langlands.URep.Class
