module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgEqns
public import Mathlib.Data.Sym.Card
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCoeff

/-!
# Monomial coefficient coordinates

Index monomials by fixed-length multisets. Universal tuple.
-/

public section
noncomputable section

open MvPolynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

section Mono

variable {J : Type} {d : ℕ}

def monoIndex (m : Sym J d) : J →₀ ℕ := by
  classical
  exact m.val.toFinsupp

theorem toMultiset_monoIndex (m : Sym J d) :
    (monoIndex m).toMultiset = m.val := by
  classical
  exact Multiset.toFinsupp_toMultiset _

theorem monoIndex_injective : Function.Injective (@monoIndex J d) :=
  fun m n h => Subtype.ext (by rw [← toMultiset_monoIndex, h, toMultiset_monoIndex])

private theorem deg_card (i : J →₀ ℕ) : Finsupp.degree i = i.toMultiset.card := by
  rw [Finsupp.degree_apply, Finsupp.card_toMultiset]; rfl

theorem degree_monoIndex (m : Sym J d) : Finsupp.degree (monoIndex m) = d := by
  rw [deg_card, toMultiset_monoIndex]
  exact m.property

theorem exists_monoIndex {i : J →₀ ℕ} (h : Finsupp.degree i = d) :
    ∃ m : Sym J d, monoIndex m = i := by
  classical
  rw [deg_card] at h
  exact ⟨⟨_,h⟩, Finsupp.toMultiset_toFinsupp _⟩

variable (R : Type) [CommRing R] (J d)

def monoCoeffMap :
    homogeneousSubmodule J R d →ₗ[R] (Sym J d → R) :=
  LinearMap.pi fun m => (lcoeff R (monoIndex m)).comp (Submodule.subtype _)

theorem monoCoeffMap_injective : Function.Injective (monoCoeffMap J d R) := by
  rw [injective_iff_map_eq_zero (monoCoeffMap ..)]
  intro p hp
  apply Subtype.ext
  ext i
  rw [Submodule.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  obtain ⟨m,rfl⟩ := exists_monoIndex (d := d) (i := i)
    (by rw [Finsupp.degree_eq_weight_one]; exact p.property h)
  exact h (congrFun hp m)

variable [Finite J]

theorem monoCoeffMap_surjective : Function.Surjective (monoCoeffMap J d R) := by
  classical
  let := Fintype.ofFinite (Sym J d)
  intro c
  refine ⟨⟨∑ m, monomial (monoIndex m) (c m),
    Submodule.sum_mem _ fun _ _ => isHomogeneous_monomial _ (degree_monoIndex _)⟩, ?_⟩
  funext m
  change (∑ n, monomial (monoIndex n) (c n)).coeff (monoIndex m) = c m
  simp [coeff_monomial, monoIndex_injective.eq_iff]

def monoCoeff : homogeneousSubmodule J R d ≃ₗ[R] (Sym J d → R) :=
  .ofBijective _ ⟨monoCoeffMap_injective .., monoCoeffMap_surjective _ _ _⟩

theorem monoCoeff_apply (p) (m) :
    monoCoeff J d R p m = p.val.coeff (monoIndex m) := by rfl

def monoBasis : Module.Basis (Sym J d) R (homogeneousSubmodule J R d) :=
  .ofEquivFun (monoCoeff ..)

theorem monoBasis_apply (m : Sym J d) :
    (monoBasis J d R m).val = monomial (monoIndex m) 1 := by
  classical
  refine congrArg Subtype.val (show monoBasis J d R m =
    ⟨_,isHomogeneous_monomial _ (degree_monoIndex m)⟩ from ?_)
  apply (monoCoeff J d R).injective
  simp [monoBasis]
  funext n
  simp [Pi.single_apply, monoCoeff_apply, coeff_monomial, monoIndex_injective.eq_iff, eq_comm]

end Mono

/-- Coordinates on the parameter space. -/
abbrev Format.Coeffs (P : Format) := Σ i : P.I, Sym P.J (P.d i)

namespace Eqns

def coeffIso (P : Format) (R : Type) [CommRing R] :
    Eqns P R ≃ₗ[R] (P.Coeffs → R) :=
  linearEquivPi P R ≪≫ₗ LinearEquiv.piCongrRight (fun _ => monoCoeff ..) ≪≫ₗ
    (LinearEquiv.piCurry R (fun (_ : P.I) _ => R)).symm

variable {P : Format} {R S : Type} [CommRing R] [CommRing S] (f : Eqns P R)

theorem coeffIso_apply (c) :
    coeffIso P R f c = (f c.1).coeff (monoIndex c.2) := by rfl

theorem coeffIso_map (a : R →+* S) (c) :
    coeffIso P S (f.map a) c = a (coeffIso P R f c) := by
  rw [coeffIso_apply, coeffIso_apply, map_apply, coeff_map]

/-- Universal tuple. -/
def universal (P : Format) (R : Type) [CommRing R] :
    Eqns P (MvPolynomial P.Coeffs R) :=
  (coeffIso ..).symm X

theorem coeffIso_universal :
    coeffIso _ _ (universal P R) = X :=
  (coeffIso ..).apply_symm_apply _

theorem universal_map_iff (a : MvPolynomial P.Coeffs S →+* R) :
    (universal P S).map a = f ↔ ∀ c, a (X c) = coeffIso P R f c := by
  rw [← (coeffIso P R).injective.eq_iff, funext_iff]
  simp_rw [coeffIso_map, coeffIso_universal]

@[expose] def classify (a : S →+* R) : MvPolynomial P.Coeffs S →+* R :=
  eval₂Hom a (coeffIso P R f)

@[simp] theorem classify_C (a : S →+* R) (s) : f.classify a (C s) = a s := eval₂_C ..
@[simp] theorem classify_X (a : S →+* R) (c) :
    f.classify a (X c) = coeffIso P R f c := eval₂_X ..

theorem universal_map_classify (a : S →+* R) :
    (universal P S).map (f.classify a) = f :=
  (f.universal_map_iff _).mpr (f.classify_X a)

theorem comp_classify {T : Type} [CommRing T] (b : R →+* T) (a : S →+* R) :
    b.comp (f.classify a) = (f.map b).classify (b.comp a) := by
  apply MvPolynomial.ringHom_ext <;> simp [coeffIso_map]

end Eqns

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
