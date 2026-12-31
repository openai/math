module

public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.ProdTensor
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Eigenvalues and determinants of parameters

These invariants depend only on characters in characteristic zero; we access this through
the corresponding representation API.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

namespace Param

open Extensions

variable (P Q : Param G) (g : G)

/-- Compute eigenvalues from any representative. -/
theorem roots_of_char (X : FRep ℂ G) (h : P.char = X.char) :
    P.roots = X.roots :=
  FRep.roots_eq_of_char_eq (P.char_rep.trans h)

/-- Compute determinant from any representative. -/
theorem det_of_char (X : FRep ℂ G) (h : P.char = X.char) :
    P.det = X.det :=
  FRep.det_eq_of_char_eq (P.char_rep.trans h)

@[simp] theorem zero_notMem_roots : 0 ∉ P.roots g :=
  P.rep.zero_notMem_roots g

@[simp] theorem card_roots : (P.roots g).card = P.dim :=
  P.rep.card_roots g

@[simp] theorem prod_roots : (P.roots g).prod = P.det g :=
  P.rep.prod_roots g

@[simp] theorem sum_roots : (P.roots g).sum = P.char g :=
  (P.rep.sum_roots g).trans (congr_fun P.char_rep g)

theorem powerSum_roots (n : ℕ) : (P.roots g).powerSum n = P.char (g ^ n) :=
  (P.rep.powerSum_roots g n).trans (congr_fun P.char_rep _)

theorem zpowerSum_roots (n : ℤ) : (P.roots g).zpowerSum n = P.char (g ^ n) :=
  (P.rep.zpowerSum_roots g n).trans (congr_fun P.char_rep _)

theorem roots_one_group : P.roots 1 = Multiset.replicate P.dim 1 :=
  P.rep.roots_one_group

theorem roots_mul_comm (h : G) : P.roots (g * h) = P.roots (h * g) :=
  P.rep.roots_mul_comm g h

theorem roots_conj (h : G) : P.roots (g * h * g⁻¹) = P.roots h :=
  P.rep.roots_conj g h

theorem roots_pow (n : ℕ) : P.roots (g ^ n) = (P.roots g).map (· ^ n) :=
  P.rep.roots_pow g n

theorem roots_inv : P.roots g⁻¹ = (P.roots g).map (·⁻¹) :=
  P.rep.roots_inv g

theorem roots_zpow (n : ℤ) : P.roots (g ^ n) = (P.roots g).map (· ^ n) :=
  P.rep.roots_zpow g n

@[simp] theorem roots_zero : (0 : Param G).roots g = 0 := by
  rw [roots_of_char _ 0 FRep.char_zero.symm, FRep.roots_zero]

@[simp] theorem roots_one : (1 : Param G).roots g = {1} := by
  rw [roots_of_char _ 1 FRep.char_one.symm, FRep.roots_one]

@[simp] theorem roots_add : (P + Q).roots g = P.roots g + Q.roots g := by
  rw [roots_of_char _ (P.rep.prod Q.rep) (by simp)]
  exact P.rep.roots_prod Q.rep g

theorem roots_mul : (P * Q).roots g = (P.roots g).tensor (Q.roots g) := by
  rw [roots_of_char _ (P.rep.tensor Q.rep) (by simp)]
  exact P.rep.roots_tensor Q.rep g

theorem roots_dual_eq [ContinuousInv G] : P.dual.roots g = P.roots g⁻¹ := by
  rw [roots_of_char _ P.rep.dual (by funext; simp)]
  exact P.rep.roots_dual_eq g

theorem roots_dual [ContinuousInv G] :
    P.dual.roots g = (P.roots g).map (·⁻¹) :=
  (P.roots_dual_eq g).trans (P.roots_inv g)

@[simp] theorem roots_comp (f : H →ₜ* G) (x : H) :
    (P.comp f).roots x = P.roots (f x) := by
  rw [roots_of_char _ (P.rep.comp f.toMonoidHom)
    (by funext y; exact (congr_fun P.char_rep (f y)).symm)]
  rfl

theorem roots_box (R : Param H) (x : G × H) :
    (P.box R).roots x = (P.roots x.1).tensor (R.roots x.2) := by
  rw [box, roots_mul, roots_comp, roots_comp]
  rfl

@[simp] theorem roots_line (χ : G →ₜ* ℂ) : (line χ).roots g = {χ g} := by
  rw [roots_of_char _ (FRep.line χ.toMonoidHom)
    (funext fun x => (FRep.char_line _ x).symm)]
  exact FRep.roots_line ..

@[simp] theorem roots_lineUnit (χ : G →ₜ* ℂˣ) :
    (lineUnit χ).roots g = {(χ g : ℂ)} := roots_line ..

theorem roots_twist [HasTime G] (s : ℂ) :
    (P.twist s).roots g =
      (P.roots g).map (Complex.exp (s * HasTime.time g) * ·) := by
  rw [twist, roots_mul, roots_line, Multiset.singleton_tensor, HasTime.expChar_apply]

/-- Multiset of eigenvalues as an additive map. -/
def rootsHom : Param G →+ Multiset ℂ where
  toFun P := P.roots g
  map_zero' := roots_zero g
  map_add' P Q := roots_add P Q g

@[simp] theorem rootsHom_apply : rootsHom g P = P.roots g := rfl

@[simp] theorem roots_sum {ι : Type*} (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).roots g = ∑ i ∈ t, (p i).roots g :=
  map_sum (rootsHom g) p t

@[simp] theorem roots_multiset_sum (s : Multiset (Param G)) :
    s.sum.roots g = (s.map (·.roots g)).sum :=
  map_multiset_sum (rootsHom g) s

@[simp] theorem roots_nsmul (n : ℕ) : (n • P).roots g = n • P.roots g :=
  map_nsmul (rootsHom g) n P

@[simp] theorem roots_natCast (n : ℕ) :
    (n : Param G).roots g = Multiset.replicate n 1 := by
  rw [← nsmul_one, roots_nsmul, roots_one, Multiset.nsmul_singleton]

/-! ## Determinant -/

@[simp] theorem det_zero : (0 : Param G).det = 1 := by
  rw [det_of_char _ 0 FRep.char_zero.symm, FRep.det_zero]

@[simp] theorem det_one : (1 : Param G).det = 1 := by
  rw [det_of_char _ 1 FRep.char_one.symm, FRep.det_one]

@[simp] theorem det_add : (P + Q).det = P.det * Q.det := by
  rw [det_of_char _ (P.rep.prod Q.rep) (by simp)]
  exact P.rep.det_prod Q.rep

theorem det_mul : (P * Q).det = P.det ^ Q.dim * Q.det ^ P.dim := by
  apply MonoidHom.ext
  intro x
  rw [← prod_roots, roots_mul, Multiset.prod_tensor]
  simp

theorem det_dual [ContinuousInv G] : P.dual.det g = P.det g⁻¹ := by
  rw [← prod_roots, roots_dual_eq, prod_roots]

@[simp] theorem det_comp (f : H →ₜ* G) :
    (P.comp f).det = P.det.comp f.toMonoidHom := by
  apply MonoidHom.ext
  intro x
  rw [← prod_roots, roots_comp, prod_roots]
  rfl

@[simp] theorem det_line (χ : G →ₜ* ℂ) : (line χ).det = χ.toMonoidHom := by
  apply MonoidHom.ext
  intro x
  rw [← prod_roots, roots_line, Multiset.prod_singleton]
  rfl

@[simp] theorem detUnit_lineUnit (χ : G →ₜ* ℂˣ) : (lineUnit χ).detUnit = χ := by
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  rw [coe_detUnit, ← prod_roots, roots_lineUnit, Multiset.prod_singleton]

theorem det_twist [HasTime G] (s : ℂ) :
    (P.twist s).det g = Complex.exp (s * HasTime.time g) ^ P.dim * P.det g := by
  rw [twist, det_mul, det_line, dim_line, pow_one, MonoidHom.mul_apply, MonoidHom.pow_apply]
  rfl

@[simp] theorem det_multiset_sum (s : Multiset (Param G)) :
    s.sum.det = (s.map det).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

@[simp] theorem det_sum {ι : Type*} (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).det = ∏ i ∈ t, (p i).det := by
  simp only [Finset.sum, Finset.prod, det_multiset_sum, Multiset.map_map]
  rfl

@[simp] theorem det_nsmul (n : ℕ) : (n • P).det = P.det ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, det_add, ih, pow_succ]

theorem eq_lineUnit_of_dim_eq_one {P : Param G} (h : P.dim = 1) :
    P = lineUnit P.detUnit := by
  apply ext
  funext x
  rw [char_lineUnit, coe_detUnit, ← prod_roots, ← sum_roots]
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp ((P.card_roots x).trans h)
  simp [ha]

end Param

namespace FRep

variable {X : FRep ℂ G}

@[simp] theorem roots_toParam (h : X.IsContinuous) : (X.toParam h).roots = X.roots :=
  Param.roots_of_char _ _ rfl

@[simp] theorem det_toParam (h : X.IsContinuous) : (X.toParam h).det = X.det :=
  Param.det_of_char _ _ rfl

end FRep
end OAI.NumberTheory.Langlands
