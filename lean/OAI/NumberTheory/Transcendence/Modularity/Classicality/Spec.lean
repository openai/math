module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.Padics.Complex
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Classicality

open MixedTate.Modular CongruenceSubgroup Filter
open UpperHalfPlane ModularForm
open scoped MatrixGroups

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Weight-two Hecke recursion at all large primes. -/
def Recurs (a : ℕ → ℂ) (t d : Nat.Primes → ℂ) : Prop :=
  ∀ᶠ (l : Nat.Primes) in cofinite, ∀ n : ℕ, t l * a n =
    a (l.val * n) + (l.val : ℂ) * d l * (if l.val ∣ n then a (n / l.val) else 0)

/-- Weight-two automorphy with matching good eigenvalues. -/
def Realized (t d : Nat.Primes → ℂ) : Prop :=
  ∃ f : Weight.Newform 0, ∀ᶠ (l : Nat.Primes) in cofinite, f.a l.val = t l ∧ f.eps l.val = d l

class Extraction : Prop where
  cusp {t d : Nat.Primes → ℂ} {N : ℕ} [NeZero N] (f : CuspForm (Gamma1 N) 2)
    (hne : f ≠ 0) (h : Recurs (coeff f) t d) : Realized t d
  twist {N : ℕ} [NeZero N] (f : Weight.Newform 0) (χ : DirichletCharacter ℂ N) :
    Realized (fun l => χ l.val * f.a l.val) (fun l => χ l.val ^ 2 * f.eps l.val)

open Function.Periodic in
def series (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, a n * qParam 1 z ^ n

/-- Use e.g. when growth ≪ n^0.99. -/
class Recognize : Prop where
  sum {a : ℕ → ℂ} {t d : Nat.Primes → ℂ} (a1 : a 1 = 1)
    (r : Recurs a t d) (units : ∀ᶠ (l : Nat.Primes) in cofinite, d l ≠ 0)
    (f : ℍ → ℂ)
    (hsum : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Function.Periodic.qParam 1 z ^ n) (f z))
    (hcusp : ∀ γ : SL(2, ℤ), IsZeroAtImInfty (f ∣[(2 : ℤ)] γ))
    (fin : (Set.range fun γ : SL(2, ℤ) => f ∣[(2 : ℤ)] γ).Finite) :
    Realized t d
  finite {a : ℕ → ℂ} {t d : Nat.Primes → ℂ}
    (a0 : a 0 = 0) (a1 : a 1 = 1) (growth : a =o[atTop] (fun n : ℕ => (n : ℝ)))
    (r : Recurs a t d) (units : ∀ᶠ (l : Nat.Primes) in cofinite, d l ≠ 0)
    (fin : (Set.range fun γ : SL(2, ℤ) => series a ∣[(2 : ℤ)] γ).Finite) :
    Realized t d

/-- Columns evaluating (x^weight times) q-coefficients at integer indices, of iterated
normalized derivatives of cuspidal forms at level Γ(N).
For fixed level and maximum weight W, their span has dimension O((W+1)^3). -/
def columns (N W : ℕ) : Submodule ℂ (ℕ → ℕ → ℂ) :=
  Submodule.span ℂ {h | ∃ (k j : ℕ) (_ : 2 ≤ k) (_ : k + 2*j ≤ W)
    (f : CuspForm Γ(N) k), h = fun x n : ℕ =>
      (x : ℂ)^(k + 2*j) * (n : ℂ)^j * (qExpansion N f).coeff (n*N)}

/-- Target coefficient for approximation. The factor Δ^B is fixed. -/
def wanted (a : ℕ → ℂ) (B x n : ℕ) : ℂ :=
  (x : ℂ)^(2+12*B) * (qExpansion 1 ModularForm.discriminant ^ B * PowerSeries.mk a).coeff n

/-- A convenient power parametrization of a near-linear tradeoff. -/
def Approx (a : ℕ → ℂ) (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ) : Prop :=
  ∃ B k N : ℕ, N ≠ 0 ∧ ∀ᶠ m : ℕ in atTop,
    ∃ h ∈ columns N (m^21), ∀ x : ℕ, x ≡ 1 [MOD p.val ^ k] →
      ∀ n, ‖ι.symm (h x n - wanted a B x n)‖ ≤ (p.val : ℝ)⁻¹ ^ (m^20)

/-- Classicality input for modularity lifting. -/
class Criterion : Prop where
  fromApprox {a : ℕ → ℂ} (a0 : a 0 = 0) (a1 : a 1 = 1)
    (integral : ∀ n, ∃ z : ℤ, (z : ℂ) = a n)
    (growth : a =o[atTop] (fun n : ℕ => (n : ℝ)))
    {t : Nat.Primes → ℂ} (r : Recurs a t 1)
    {p : Nat.Primes} {ι : PadicAlgCl p ≃+* ℂ} (approx : Approx a p ι) :
    Realized t 1

/-- Mixed-weight Sturm estimate for quasimodular forms. The q-expansion
speaks of q^(n/N) or q^n respectively. -/
class Detection : Prop where
  level (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ (D : ℕ) (f : (k : ℕ) → ℕ → CuspForm Γ(N) (Weight.wt k)),
      (∀ n ≤ C * (D + 1)^8, (∑ k ∈ Finset.range (D+1),
        ∑ j ∈ Finset.range (D+1), (n : ℂ)^j * (qExpansion N (f k j)).coeff n) = 0) →
      ∀ k ≤ D, ∀ j ≤ D, f k j = 0
  level1 (N : ℕ) [NeZero N] :
    ∃ C : ℕ, ∀ (D : ℕ) (f : (k : ℕ) → ℕ → Weight.Forms k N),
      (∀ n ≤ C * (D + 1)^8, (∑ k ∈ Finset.range (D+1),
        ∑ j ∈ Finset.range (D+1), (n : ℂ)^j * coeff (f k j) n) = 0) →
      ∀ k ≤ D, ∀ j ≤ D, f k j = 0

end OAI.NumberTheory.Transcendence.Modularity.Classicality
