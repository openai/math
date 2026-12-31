module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Operations on unitary classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {ι : Type*}

namespace URep.Class

variable (x y : Class G)

@[simp] theorem dim_toClass : x.toClass.dim = x.dim :=
  x.rep_iso.symm.dim.trans x.urep.dim_rep

@[simp] theorem char_toClass : x.toClass.char = x.char :=
  x.rep_iso.symm.char.trans x.urep.char_rep

theorem det_toClass : x.toClass.det = x.det := rfl

theorem homDim_toClass : x.toClass.homDim y.toClass = x.homDim y := rfl

@[simp] theorem toClass_sum (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).toClass = ∑ i ∈ s, (v i).toClass :=
  map_sum (toClassHom G) v s

@[simp] theorem toClass_pow (n : ℕ) : (x ^ n).toClass = x.toClass ^ n :=
  map_pow (toClassHom G) x n

@[simp] theorem dim_zero : (0 : Class G).dim = 0 := by
  rw [← dim_toClass, toClass_zero]; simp

@[simp] theorem dim_one : (1 : Class G).dim = 1 := by
  rw [← dim_toClass, toClass_one]; simp

@[simp] theorem dim_add : (x + y).dim = x.dim + y.dim := by
  rw [← dim_toClass, toClass_add]; simp

@[simp] theorem dim_mul : (x * y).dim = x.dim * y.dim := by
  rw [← dim_toClass, toClass_mul]; simp

/-- Dimension as a semiring hom. -/
def dimHom (G : Type*) [Group G] [TopologicalSpace G] : Class G →+* ℕ where
  toFun t := t.dim
  map_zero' := dim_zero
  map_one' := dim_one
  map_add' u v := dim_add u v
  map_mul' u v := dim_mul u v

@[simp] theorem dimHom_apply : dimHom G x = x.dim := rfl

@[simp] theorem dim_sum (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).dim = ∑ i ∈ s, (v i).dim :=
  map_sum (dimHom G) v s

@[simp] theorem dim_pow (n : ℕ) : (x ^ n).dim = x.dim ^ n :=
  map_pow (dimHom G) x n

@[simp] theorem char_zero : (0 : Class G).char = 0 := by
  rw [← char_toClass, toClass_zero]; simp

@[simp] theorem char_one : (1 : Class G).char = 1 := by
  rw [← char_toClass, toClass_one]; simp

@[simp] theorem char_add : (x + y).char = x.char + y.char := by
  rw [← char_toClass, toClass_add]; simp

@[simp] theorem char_mul : (x * y).char = x.char * y.char := by
  rw [← char_toClass, toClass_mul]; simp

/-- Character as a semiring hom. -/
def charHom (G : Type*) [Group G] [TopologicalSpace G] : Class G →+* (G → ℂ) where
  toFun t := t.char
  map_zero' := char_zero
  map_one' := char_one
  map_add' u v := char_add u v
  map_mul' u v := char_mul u v

@[simp] theorem charHom_apply : charHom G x = x.char := rfl

@[simp] theorem char_sum (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).char = ∑ i ∈ s, (v i).char :=
  map_sum (charHom G) v s

@[simp] theorem char_pow (n : ℕ) : (x ^ n).char = x.char ^ n :=
  map_pow (charHom G) x n

@[simp] theorem dual_zero : (0 : Class G).dual = 0 := by
  apply ext; simp

@[simp] theorem dual_one : (1 : Class G).dual = 1 := by
  apply ext; simp

@[simp] theorem dual_add : (x + y).dual = x.dual + y.dual := by
  apply ext; simp

@[simp] theorem dual_mul : (x * y).dual = x.dual * y.dual := by
  apply ext; simp

/-- Contragredient as a semiring hom. -/
def dualHom (G : Type*) [Group G] [TopologicalSpace G] : Class G →+* Class G where
  toFun t := t.dual
  map_zero' := dual_zero
  map_one' := dual_one
  map_add' u v := dual_add u v
  map_mul' u v := dual_mul u v

@[simp] theorem dualHom_apply : dualHom G x = x.dual := rfl

@[simp] theorem dual_sum (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).dual = ∑ i ∈ s, (v i).dual :=
  map_sum (dualHom G) v s

@[simp] theorem dual_pow (n : ℕ) : (x ^ n).dual = x.dual ^ n :=
  map_pow (dualHom G) x n

@[simp] theorem comp_zero (f : H →ₜ* G) : (0 : Class G).comp f = 0 := by
  apply ext; simp

@[simp] theorem comp_one (f : H →ₜ* G) : (1 : Class G).comp f = 1 := by
  apply ext; simp

@[simp] theorem comp_add (f : H →ₜ* G) : (x + y).comp f = x.comp f + y.comp f := by
  apply ext; simp

@[simp] theorem comp_mul (f : H →ₜ* G) : (x * y).comp f = x.comp f * y.comp f := by
  apply ext; simp

/-- Pullback as a semiring hom. -/
def compHom (f : H →ₜ* G) : Class G →+* Class H where
  toFun t := t.comp f
  map_zero' := comp_zero f
  map_one' := comp_one f
  map_add' u v := comp_add u v f
  map_mul' u v := comp_mul u v f

@[simp] theorem compHom_apply (f : H →ₜ* G) : compHom f x = x.comp f := rfl

@[simp] theorem comp_sum (f : H →ₜ* G) (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).comp f = ∑ i ∈ s, (v i).comp f :=
  map_sum (compHom f) v s

@[simp] theorem comp_pow (f : H →ₜ* G) (n : ℕ) : (x ^ n).comp f = (x.comp f) ^ n :=
  map_pow (compHom f) x n

@[simp] theorem dim_eq_zero : x.dim = 0 ↔ x = 0 := by
  rw [← dim_toClass, FRep.Class.dim_eq_zero, ← toClass_zero, toClass_injective.eq_iff]

@[simp] theorem dim_dual : x.dual.dim = x.dim := by
  rw [← dim_toClass, toClass_dual]; simp

@[simp] theorem dim_comp (f : H →ₜ* G) : (x.comp f).dim = x.dim := by
  rw [← dim_toClass, toClass_comp]; simp

@[simp] theorem char_dual (g : G) : x.dual.char g = x.char g⁻¹ := by
  rw [← char_toClass, toClass_dual]; simp

@[simp] theorem char_comp (f : H →ₜ* G) (a : H) : (x.comp f).char a = x.char (f a) := by
  rw [← char_toClass, toClass_comp, FRep.Class.char_comp, char_toClass]
  rfl

@[simp] theorem dual_dual : x.dual.dual = x := by apply ext; simp

theorem comp_dual (f : H →ₜ* G) : x.dual.comp f = (x.comp f).dual :=
  ext (x.toClass.comp_dual f.toMonoidHom)

@[simp] theorem comp_id : x.comp (.id G) = x :=
  ext x.toClass.comp_id

theorem comp_comp {K : Type*} [Group K] [TopologicalSpace K]
    (f : H →ₜ* G) (e : K →ₜ* H) :
    (x.comp f).comp e = x.comp (f.comp e) :=
  ext (x.toClass.comp_comp f.toMonoidHom e.toMonoidHom)

@[simp] theorem char_one_group : x.char 1 = x.dim := x.urep.char_one

theorem continuous_char : Continuous x.char := x.urep.continuous_char

theorem char_conj (g h : G) : x.char (g * h * g⁻¹) = x.char h :=
  x.urep.char_conj g h

open scoped ComplexConjugate in
theorem char_inv (g : G) : x.char g⁻¹ = conj (x.char g) := x.urep.char_inv g

theorem norm_char_le (g : G) : ‖x.char g‖ ≤ x.dim := x.urep.norm_char_le g

@[simp] theorem det_zero : (0 : Class G).det = 1 := FRep.Class.det_zero

@[simp] theorem det_one : (1 : Class G).det = 1 := FRep.Class.det_one

@[simp] theorem det_add : (x + y).det = x.det * y.det := x.toClass.det_add y.toClass

@[simp] theorem det_dual (g : G) : x.dual.det g = x.det g⁻¹ := x.toClass.det_dual g

@[simp] theorem det_comp (f : H →ₜ* G) : (x.comp f).det = x.det.comp f :=
  x.toClass.det_comp f.toMonoidHom

variable (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1)

@[simp] theorem dim_line : (line χ hu).dim = 1 := by
  rw [← dim_toClass, toClass_line]; simp

@[simp] theorem char_line (g : G) : (line χ hu).char g = χ g := by
  rw [← char_toClass, toClass_line, FRep.Class.char_cl, FRep.char_line]
  rfl

@[simp] theorem det_line : (line χ hu).det = χ := by
  rw [← det_toClass, toClass_line]; simp

theorem rep_add : (x + y).rep.Iso (x.rep.prod y.rep) := by
  rw [← FRep.cl_eq_iff, rep_cl, FRep.cl_prod, rep_cl, rep_cl, toClass_add]

theorem rep_mul : (x * y).rep.Iso (x.rep.tensor y.rep) := by
  rw [← FRep.cl_eq_iff, rep_cl, FRep.cl_tensor, rep_cl, rep_cl, toClass_mul]

theorem rep_comp (f : H →ₜ* G) : (x.comp f).rep.Iso (x.rep.comp f) := by
  rw [← FRep.cl_eq_iff, rep_cl, FRep.cl_comp, rep_cl, toClass_comp]

theorem rep_dual : x.dual.rep.Iso x.rep.dual := by
  rw [← FRep.cl_eq_iff, rep_cl, FRep.cl_dual, rep_cl, toClass_dual]

end URep.Class

namespace FRep

variable (X : FRep ℂ G) (h : X.UNITARY)

@[simp] theorem dim_ucl : (X.ucl h).dim = X.dim := by
  rw [← URep.Class.dim_toClass, toClass_ucl, Class.dim_cl]

@[simp] theorem char_ucl : (X.ucl h).char = X.char := by
  rw [← URep.Class.char_toClass, toClass_ucl, Class.char_cl]

@[simp] theorem det_ucl : (X.ucl h).det = X.det :=
  Class.det_cl _

end FRep

namespace URep

@[simp] theorem dim_cl (X : URep G) : X.cl.dim = X.dim :=
  (X.rep.dim_ucl X.rep_UNITARY).trans X.dim_rep

@[simp] theorem char_cl (X : URep G) : X.cl.char = X.char :=
  (X.rep.char_ucl X.rep_UNITARY).trans X.char_rep

end URep

end OAI.NumberTheory.Langlands
