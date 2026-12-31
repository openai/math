module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.RootsClass
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Spectra of unitary representations
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem FRep.UNITARY.norm_root {X : FRep ℂ G} (hx : X.UNITARY)
    {g : G} {z : ℂ} (hz : z ∈ X.roots g) : ‖z‖ = 1 := by
  obtain ⟨Y, he⟩ := hx
  rw [he.roots, FRep.roots, Polynomial.mem_roots (Y.rep.charpoly_monic g).ne_zero] at hz
  have : (Y.act g).HasEigenvalue z :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr hz
  obtain ⟨v, hv⟩ := this.exists_hasEigenvector
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv.2)
  rw [← norm_smul, ← hv.apply_eq_smul, Y.norm_act, one_mul]

@[simp] theorem FRep.roots_ucl (X : FRep ℂ G) (hx : X.UNITARY) :
    (X.ucl hx).roots = X.roots :=
  FRep.Class.roots_cl _

namespace URep.Class

open Extensions

variable (x y : Class G) (g : G)

theorem roots_toClass : x.toClass.roots = x.roots := rfl

@[simp] theorem roots_rep : x.rep.roots = x.roots := x.rep_iso.roots

theorem norm_root {g : G} {z : ℂ} (hz : z ∈ x.roots g) : ‖z‖ = 1 :=
  x.unitary.out.norm_root hz

@[simp] theorem zero_notMem_roots : 0 ∉ x.roots g := x.toClass.zero_notMem_roots g

@[simp] theorem roots_zero : (0 : Class G).roots g = 0 := FRep.Class.roots_zero g

@[simp] theorem roots_one : (1 : Class G).roots g = {1} := FRep.Class.roots_one g

theorem roots_add : (x + y).roots g = x.roots g + y.roots g :=
  x.toClass.roots_add y.toClass g

theorem roots_mul : (x * y).roots g = (x.roots g).tensor (y.roots g) :=
  x.toClass.roots_mul y.toClass g

theorem roots_dual : x.dual.roots g = (x.roots g).map (·⁻¹) :=
  x.toClass.roots_dual g

@[simp] theorem roots_comp (f : H →ₜ* G) (a : H) :
    (x.comp f).roots a = x.roots (f a) :=
  x.toClass.roots_comp f.toMonoidHom a

@[simp] theorem roots_line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    (line χ hu).roots g = {χ g} := by
  simp [line]

theorem roots_sum {ι : Type*} (v : ι → Class G) (s : Finset ι) :
    (∑ i ∈ s, v i).roots g = ∑ i ∈ s, (v i).roots g := by
  rw [← roots_toClass, toClass_sum, FRep.Class.roots_sum]
  rfl

@[simp] theorem card_roots : (x.roots g).card = x.dim :=
  (x.toClass.card_roots g).trans x.dim_toClass

@[simp] theorem prod_roots : (x.roots g).prod = x.det g := x.toClass.prod_roots g

@[simp] theorem sum_roots : (x.roots g).sum = x.char g :=
  (x.toClass.sum_roots g).trans (congrFun x.char_toClass g)

theorem roots_conj (h : G) : x.roots (g * h * g⁻¹) = x.roots h := x.toClass.roots_conj g h

theorem roots_pow (n : ℕ) : x.roots (g ^ n) = (x.roots g).map (· ^ n) :=
  x.toClass.out.roots_pow g n

theorem roots_inv : x.roots g⁻¹ = (x.roots g).map (·⁻¹) :=
  x.toClass.out.roots_inv g

theorem roots_dual_conj : x.dual.roots g = (x.roots g).map conj := by
  rw [roots_dual]
  exact Multiset.map_congr rfl fun _ hz ↦ Complex.inv_eq_conj (x.norm_root hz)

theorem norm_det : ‖x.det g‖ = 1 := by
  rw [← prod_roots]
  have hu : ∀ z ∈ x.roots g, ‖z‖ = 1 := fun _ hz ↦ x.norm_root hz
  generalize x.roots g = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, hu a (Multiset.mem_cons_self ..), one_mul]
    exact ih (fun z hz => hu z (Multiset.mem_cons_of_mem hz))

end URep.Class
end OAI.NumberTheory.Langlands
