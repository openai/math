module

public import OAI.NumberTheory.Langlands.SymmetricPower.Basic
public import OAI.LinearAlgebra.Langlands.Sym.Tuple
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Monomial basis of a symmetric power
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SymmetricPower
open _root_.SymmetricPower
open LinearAlgebra.Langlands
open scoped TensorProduct
open Module

variable {R : Type} [CommSemiring R]
variable {M N : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable {α : Type*} (b : Basis α R M) {n : ℕ}

theorem ext_basis {f g : Sym[R]^n M →ₗ[R] N}
    (h : ∀ x : Fin n → α, f (tprod R (b ∘ x)) = g (tprod R (b ∘ x))) :
    f = g := by
  have hh : f.compMultilinearMap (tprod R) = g.compMultilinearMap (tprod R) :=
    Basis.ext_multilinear (fun _ => b) h
  exact ext (fun x => DFunLike.congr_fun hh x)

/-- Multilinear extension of a function on symmetric monomials. -/
def ofBasisAux (f : Sym α n → N) :
    MultilinearMap R (fun _ : Fin n => M) N :=
  ((Basis.piTensorProduct (fun _ => b)).constr R (f ∘ Sym.ofTuple)).compMultilinearMap
    (PiTensorProduct.tprod R)

theorem ofBasisAux_apply (f : Sym α n → N) (x : Fin n → α) :
    ofBasisAux b f (b ∘ x) = f (Sym.ofTuple x) := by
  have h := (Basis.piTensorProduct (fun _ => b)).constr_basis R (f ∘ Sym.ofTuple) x
  rwa [Basis.piTensorProduct_apply] at h

/-- Lift to the symmetric power. -/
def ofBasis (f : Sym α n → N) : Sym[R]^n M →ₗ[R] N :=
  lift (ofBasisAux b f) (by
    intro e y
    have h : (ofBasisAux b f).domDomCongr e = ofBasisAux b f := by
      refine Basis.ext_multilinear (fun _ => b) (fun x => ?_)
      change ofBasisAux b f (b ∘ x ∘ e) = ofBasisAux b f (b ∘ x)
      rw [ofBasisAux_apply, ofBasisAux_apply, Sym.ofTuple_perm]
    exact DFunLike.congr_fun h y)

theorem ofBasis_apply (f : Sym α n → N) (x : Fin n → α) :
    ofBasis b f (tprod R (b ∘ x)) = f (Sym.ofTuple x) := by
  rw [ofBasis, lift_tprod, ofBasisAux_apply]

def monomial (s : Sym α n) : Sym[R]^n M :=
  tprod R (b ∘ (Sym.ofTuple_surjective s).choose)

theorem monomial_ofTuple (x : Fin n → α) :
    monomial b (Sym.ofTuple x) = tprod R (b ∘ x) := by
  obtain ⟨e, h⟩ := Sym.ofTuple_eq_iff.mp (Sym.ofTuple_surjective (Sym.ofTuple x)).choose_spec
  rw [monomial, ← h]
  exact tprod_equiv e (b ∘ x)

variable (n)

/-- Basis of Symⁿ M indexed by multisets of basis elements; a monomial
is simply the symmetric tensor of those elements. -/
def basis : Basis (Sym α n) R Sym[R]^n M :=
  let B := (Finsupp.basisSingleOne : Basis (Sym α n) R (Sym α n →₀ R))
  Basis.ofRepr <| LinearEquiv.ofLinearMap (ofBasis b B) (B.constr R (monomial b))
    (by
      apply B.ext
      intro s
      obtain ⟨x, rfl⟩ := Sym.ofTuple_surjective s
      rw [LinearMap.comp_apply, Basis.constr_basis, monomial_ofTuple, ofBasis_apply,
        LinearMap.id_apply])
    (by
      apply ext_basis b
      intro x
      rw [LinearMap.comp_apply, ofBasis_apply, Basis.constr_basis, monomial_ofTuple,
        LinearMap.id_apply])

theorem basis_ofTuple (x : Fin n → α) :
    basis b n (Sym.ofTuple x) = tprod R (b ∘ x) := by
  apply (basis b n).repr.injective
  rw [Basis.repr_self]
  exact (ofBasis_apply b Finsupp.basisSingleOne x).symm

variable {n}

theorem map_basis_of_diagonal
    (c : Basis α R N) (f : M →ₗ[R] N) (r : α → R)
    (hf : ∀ a, f (b a) = r a • c a) (s : Sym α n) :
    map (Fin n) f (basis b n s) =
      ((s : Multiset α).map r).prod • basis c n s := by
  obtain ⟨x, rfl⟩ := Sym.ofTuple_surjective s
  rw [basis_ofTuple, basis_ofTuple, map_tprod, Sym.coe_ofTuple, Multiset.map_map]
  simp only [Function.comp_apply, hf]
  exact MultilinearMap.map_smul_univ _ (r ∘ x) (c ∘ x)

variable (R M n)

theorem finrank_symmetricPower [StrongRankCondition R] [Module.Free R M]
    [Module.Finite R M] :
    finrank R Sym[R]^n M = (finrank R M).multichoose n := by
  rw [finrank_eq_card_basis (basis (finBasis R M) n), Sym.card_sym_fin_eq_multichoose]

end OAI.NumberTheory.Langlands.SymmetricPower
