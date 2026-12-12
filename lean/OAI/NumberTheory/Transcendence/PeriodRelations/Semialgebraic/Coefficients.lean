module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Field of coefficients (VII #3)

Predicate and sugar lemmas using `MvPolynomial.coeffsSubring`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic
open MvPolynomial

variable {σ τ R : Type*} [CommRing R] [Algebra R ℂ]

/-- All coefficients in E, via the given algebra map into ℂ. -/
def CoeffsIn (E : IntermediateField ℚ ℂ) (p : MvPolynomial σ R) : Prop :=
  ∀ m, algebraMap R ℂ (p.coeff m) ∈ E

def coeffRing (σ R : Type*) [CommRing R] [Algebra R ℂ] (E : IntermediateField ℚ ℂ) :
    Subring (MvPolynomial σ R) :=
  coeffsSubring σ (E.toSubfield.toSubring.comap (algebraMap R ℂ))

namespace CoeffsIn

variable {E F : IntermediateField ℚ ℂ} {p q : MvPolynomial σ R}

theorem iff : CoeffsIn E p ↔ p ∈ coeffRing σ R E := Iff.rfl

theorem mono (h : CoeffsIn E p) (le : E ≤ F) : CoeffsIn F p :=
  fun m => le (h m)

theorem zero : CoeffsIn E (0 : MvPolynomial σ R) := (coeffRing σ R E).zero_mem

theorem one : CoeffsIn E (1 : MvPolynomial σ R) := (coeffRing σ R E).one_mem

theorem add (hp : CoeffsIn E p) (hq : CoeffsIn E q) : CoeffsIn E (p + q) :=
  (coeffRing σ R E).add_mem hp hq

theorem mul (hp : CoeffsIn E p) (hq : CoeffsIn E q) : CoeffsIn E (p * q) :=
  (coeffRing σ R E).mul_mem hp hq

theorem neg (hp : CoeffsIn E p) : CoeffsIn E (-p) :=
  (coeffRing σ R E).neg_mem hp

theorem sub (hp : CoeffsIn E p) (hq : CoeffsIn E q) : CoeffsIn E (p - q) :=
  (coeffRing σ R E).sub_mem hp hq

theorem pow (hp : CoeffsIn E p) (n : ℕ) : CoeffsIn E (p ^ n) :=
  (coeffRing σ R E).pow_mem hp _

theorem sum {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ R}
    (h : ∀ i ∈ s, CoeffsIn E (f i)) : CoeffsIn E (∑ i ∈ s, f i) :=
  (coeffRing σ R E).sum_mem h

theorem prod {ι : Type*} {s : Finset ι} {f : ι → MvPolynomial σ R}
    (h : ∀ i ∈ s, CoeffsIn E (f i)) : CoeffsIn E (∏ i ∈ s, f i) :=
  (coeffRing σ R E).prod_mem h

theorem monomial {m : σ →₀ ℕ} {c : R} (h : algebraMap R ℂ c ∈ E) :
    CoeffsIn E (monomial m c) :=
  iff.mpr (monomial_mem_coeffsSubring.mpr h)

theorem C {c : R} (h : algebraMap R ℂ c ∈ E) :
    CoeffsIn E (C c : MvPolynomial σ R) :=
  iff.mpr (C_mem_coeffsSubring.mpr h)

theorem X {i : σ} : CoeffsIn E (X i : MvPolynomial σ R) :=
  iff.mpr (X_mem_coeffsSubring i)

theorem bind₁ (hp : CoeffsIn E p) {x : σ → MvPolynomial τ R}
    (hx : ∀ i, CoeffsIn E (x i)) : CoeffsIn E (bind₁ x p) :=
  iff.mpr (bind₁_mem_coeffsSubring (iff.mp hp) hx)

theorem rename (hp : CoeffsIn E p) (f : σ → τ) : CoeffsIn E (rename f p) := by
  rw [rename_eq_aeval]
  exact hp.bind₁ fun _ => X

theorem map_iff {S : Type*} [CommRing S] [Algebra S ℂ]
    [Algebra R S] [IsScalarTower R S ℂ] :
    CoeffsIn E (map (algebraMap R S) p) ↔ CoeffsIn E p := by
  simp only [CoeffsIn, coeff_map, ← IsScalarTower.algebraMap_apply]

theorem aeval (hp : CoeffsIn E p) {x : σ → ℂ} (hx : ∀ i, x i ∈ E) :
    aeval x p ∈ E :=
  eval₂_mem (fun m _ => hp m) hx

end CoeffsIn
end OAI.NumberTheory.Transcendence.PeriodRelations.Semialgebraic
